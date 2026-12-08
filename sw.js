/* The service worker (written by webbuild.py): keeps the site on this device so it opens fast and without a network. */
const CORE=["./", "ChessAtlas.data.5a5cdcd1a6.js", "ChessAtlas.app.bf0dc872f5.js", "manifest.dc8d785920.webmanifest", "icon.svg", "icon-192.png", "icon-512.png"],VER='d623a53a78',CACHE='chessatlas-'+VER,KEEP='chessatlas-files',ROOT=new URL('./',location).pathname;
// a file whose name carries the hash of its content (X.1a2b3c4d5e.js): it never changes
const HASHED=/\.[0-9a-f]{10}(\.\w+)$/,base=x=>new URL(x).pathname.replace(HASHED,'$1');
// the build a page says it is (<meta name="build">)
const buildOf=async res=>res&&((await res.clone().text()).match(/<meta name="build" content="(\w+)"/)||[])[1];
// tell every open page which build is current: an older page reloads or offers to (startmenu.js)
const tell=async build=>{for(const c of await self.clients.matchAll({type:'window'}))c.postMessage({build});};
// the browser's own copy can be 10 min old (GitHub Pages: max-age=600): ask the server; a 304 costs next to nothing
const fresh=u=>new Request(u,{cache:'no-cache'});
self.addEventListener('install',e=>{e.waitUntil((async()=>{const c=await caches.open(CACHE);await c.addAll(CORE.map(fresh));
 // the page must be this build (the CDN can hand out the old one for a few minutes): else no install, the next visit retries
 if(await buildOf(await c.match('./'))!==VER){await caches.delete(CACHE);throw new Error('stale page');}
 await self.skipWaiting();})());});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(ks=>Promise.all(ks.filter(k=>k!==CACHE&&k!==KEEP).map(k=>caches.delete(k))))
 .then(()=>self.clients.claim()).then(()=>tell(VER)));});
self.addEventListener('message',e=>{if(e.data==='build?'&&e.source)e.source.postMessage({build:VER});});   // a page back from history asks
// a newer copy of a file replaces the older one (same name, other hash)
async function keep(req,res){const c=await caches.open(KEEP),p=base(req.url);
 for(const k of await c.keys())if(base(k.url)===p&&k.url!==req.url)await c.delete(k);await c.put(req,res);}
self.addEventListener('fetch',e=>{const r=e.request,u=new URL(r.url);
 if(r.method!=='GET'||u.origin!==location.origin)return;   // the counter, Lichess, the coach's model: never stored here
 if(r.mode==='navigate'){   // the page: the network first (a new version at once), the device when it is slow or offline
  const net=fetch(r,{cache:'no-cache'});
  // the network copy, when it comes, is kept if it is this build; a newer build means a newer worker: fetch it now, and
  // once it is in it tells the open pages (so a page shown from the device after 3 s learns there is a new one)
  e.waitUntil(net.then(async res=>{if(!res.ok||u.pathname!==ROOT)return;const copy=res.clone(),b=await buildOf(res);
   if(b===VER)await (await caches.open(CACHE)).put('./',copy);else if(b)await self.registration.update();}).catch(()=>{}));
  e.respondWith((async()=>{const old=caches.open(CACHE).then(c=>c.match('./'));
   const late=new Promise(ok=>setTimeout(ok,3000)).then(()=>old);
   try{const res=await Promise.race([net,late]);if(res)return res;}catch(x){}
   return (await old)||net;})());
  return;}
 if(HASHED.test(u.pathname)){   // the device first
  e.respondWith((async()=>{const hit=await caches.match(r);if(hit)return hit;const res=await fetch(r);if(res.ok)keep(r,res.clone());return res;})());
  return;}
 // the app icons (no hash in their name): the network, and the device when offline
 if(CORE.includes(u.pathname.slice(ROOT.length)))e.respondWith(fetch(r).catch(()=>caches.match(r,{ignoreSearch:true}).then(x=>x||Response.error())));
});
