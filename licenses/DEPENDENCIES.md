# Dependency licences

Every jar the release uberjar bundles, built with the profiles
`+with-postgres,+with-sqlite,+with-foreign,+with-agents,+uberjar`: **74 artifacts**, 17 named by
`project.clj` and 57 pulled in transitively. The
engine's published coordinate resolves a subset of this list.

This is the companion to [`THIRD-PARTY.md`](THIRD-PARTY.md), which covers the
assets *vendored into this repo* and deliberately excludes resolved
dependencies. Publishing an artifact is what makes the second list matter: a
coordinate is a promise about a whole classpath, not about one jar.

Each licence below is read from the artifact's own POM (following the parent
chain where a POM inherits one), not from a hand-kept list. Regenerate with:

```
scripts/build-dependency-inventory.py --src=../vaelii \
    --profiles=+with-postgres,+with-sqlite,+with-foreign,+with-agents,+uberjar \
    --out=../vaelii/licenses/DEPENDENCIES.md
```

Generated 2027-01-01.

## Summary

| Licence | Artifacts |
|---|---|
| EPL-1.0 | 24 |
| EPL-2.0 OR Apache-2.0 | 19 |
| Apache-2.0 | 15 |
| MIT | 10 |
| 0BSD | 1 |
| Apache-2.0 OR EPL-1.0 | 1 |
| BSD-2-Clause | 1 |
| BSD-3-Clause | 1 |
| EPL-2.0 | 1 |
| LGPL-2.1-or-later OR Apache-2.0 | 1 |

**Nothing in the closure is GPL, AGPL or SSPL.** The one copyleft licence that
appears is LGPL-2.1-or-later, on JNA, and it appears as one half of a dual
licence the project states is the consumer's to choose:

> Java Native Access (JNA) is licensed under the LGPL, version 2.1 or later,
> or the Apache License, version 2.0. You can freely decide which license you
> want to apply to the project.

**Vaelii takes JNA under Apache-2.0.** Recording the election is the point:
an unrecorded dual licence is the one a reviewer has to re-derive.

The Eclipse and Apache licences carry no obligation the project does not
already meet by distributing this file and leaving upstream notices in the
jars intact. None of them restrict the SSPL terms under which the engine
itself is offered.

## Every artifact

`*` marks a dependency `project.clj` names directly.

| | Artifact | Version | Licence | As declared in the POM |
|---|---|---|---|---|
|  | `camel-snake-kebab/camel-snake-kebab` | 0.4.3 | EPL-1.0 | Eclipse Public License 1.0 |
| * | `cheshire/cheshire` | 6.2.1 | MIT | The MIT License |
|  | `com.fasterxml.jackson.core/jackson-core` | 2.21.8 | Apache-2.0 | The Apache Software License, Version 2.0 |
|  | `com.fasterxml.jackson.dataformat/jackson-dataformat-cbor` | 2.21.8 | Apache-2.0 | The Apache Software License, Version 2.0 |
|  | `com.fasterxml.jackson.dataformat/jackson-dataformat-smile` | 2.21.8 | Apache-2.0 | The Apache Software License, Version 2.0 |
|  | `com.github.seancorfield/next.jdbc` | 1.3.1118 | EPL-2.0 | Eclipse Public License 2.0 |
|  | `com.taoensso/encore` | 3.173.1 | EPL-1.0 | Eclipse Public License - v 1.0 |
| * | `com.taoensso/nippy` | 3.10.1 | EPL-1.0 | Eclipse Public License - v 1.0 |
| * | `com.taoensso/trove` | 1.2.0 | EPL-1.0 | Eclipse Public License - v 1.0 |
|  | `com.taoensso/truss` | 2.5.1 | EPL-1.0 | Eclipse Public License - v 1.0 |
| * | `com.vaelii/postgres` | 0.33.0 | Apache-2.0 | Apache-2.0 |
| * | `com.vaelii/sqlite` | 0.33.0 | Apache-2.0 | Apache-2.0 |
| * | `com.vaelii/vaelii-agents` | 0.35.0 | Apache-2.0 | Apache-2.0 |
| * | `com.vaelii/vaelii-foreign` | 0.28.0 | Apache-2.0 | Apache-2.0 |
|  | `com.zaxxer/HikariCP` | 7.1.0 | Apache-2.0 | The Apache Software License, Version 2.0 |
|  | `commons-codec/commons-codec` | 1.15 | Apache-2.0 | Apache License, Version 2.0 |
|  | `commons-io/commons-io` | 2.22.0 | Apache-2.0 | Apache-2.0 |
|  | `crypto-equality/crypto-equality` | 1.0.1 | EPL-1.0 | Eclipse Public License |
|  | `crypto-random/crypto-random` | 1.2.1 | EPL-1.0 | Eclipse Public License |
| * | `hiccup/hiccup` | 2.0.0 | EPL-1.0 | Eclipse Public License |
|  | `io.airlift/aircompressor` | 2.0.3 | Apache-2.0 | Apache License 2.0 |
| * | `it.unimi.dsi/fastutil-core` | 8.5.19 | Apache-2.0 | Apache License, Version 2.0 |
|  | `meta-merge/meta-merge` | 1.0.0 | EPL-1.0 | Eclipse Public License |
|  | `metosin/reitit-core` | 0.11.0 | EPL-1.0 | Eclipse Public License |
| * | `metosin/reitit-ring` | 0.11.0 | EPL-1.0 | Eclipse Public License |
| * | `net.java.dev.jna/jna` | 5.19.1 | LGPL-2.1-or-later OR Apache-2.0 | LGPL-2.1-or-later; Apache-2.0 |
|  | `org.apache.commons/commons-fileupload2-core` | 2.0.0-M5 | Apache-2.0 | Apache-2.0 |
|  | `org.checkerframework/checker-qual` | 3.55.1 | MIT | The MIT License |
| * | `org.clojure/clojure` | 1.12.8 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/core.async` | 1.9.865 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/core.cache` | 1.1.234 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/core.memoize` | 1.1.266 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/core.specs.alpha` | 0.4.74 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/data.json` | 2.5.1 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/data.priority-map` | 1.2.0 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/java.data` | 1.4.120 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/spec.alpha` | 0.5.238 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/tools.analyzer` | 1.2.0 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/tools.analyzer.jvm` | 1.3.3 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.clojure/tools.reader` | 1.6.0 | EPL-1.0 | Eclipse Public License 1.0 |
|  | `org.eclipse.jetty.ee/jetty-ee-webapp` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9.websocket/jetty-ee9-websocket-jetty-api` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9.websocket/jetty-ee9-websocket-jetty-common` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9.websocket/jetty-ee9-websocket-jetty-server` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9.websocket/jetty-ee9-websocket-servlet` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9/jetty-ee9-nested` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9/jetty-ee9-security` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9/jetty-ee9-servlet` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.ee9/jetty-ee9-webapp` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.toolchain/jetty-jakarta-servlet-api` | 5.0.2 | Apache-2.0 OR EPL-1.0 | Apache Software License - Version 2.0; Eclipse Public License - Version 1.0 |
|  | `org.eclipse.jetty.websocket/jetty-websocket-core-common` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty.websocket/jetty-websocket-core-server` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-http` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-io` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-security` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-server` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-session` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-unixdomain-server` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-util` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.eclipse.jetty/jetty-xml` | 12.1.14 | EPL-2.0 OR Apache-2.0 | EPL-2.0; Apache-2.0 |
|  | `org.ow2.asm/asm` | 9.2 | BSD-3-Clause | BSD-3-Clause |
|  | `org.postgresql/postgresql` | 42.7.13 | BSD-2-Clause | BSD-2-Clause |
|  | `org.ring-clojure/ring-core-protocols` | 1.15.6 | MIT | The MIT License |
|  | `org.ring-clojure/ring-jakarta-servlet` | 1.15.6 | MIT | The MIT License |
|  | `org.ring-clojure/ring-websocket-protocols` | 1.15.6 | MIT | The MIT License |
| * | `org.roaringbitmap/RoaringBitmap` | 2.0.0 | Apache-2.0 | Apache 2 |
|  | `org.slf4j/slf4j-api` | 2.0.20 | MIT | MIT |
| * | `org.slf4j/slf4j-nop` | 2.0.20 | MIT | MIT |
| * | `org.tukaani/xz` | 1.13 | 0BSD | 0BSD |
|  | `org.xerial/sqlite-jdbc` | 3.53.4.0 | Apache-2.0 | The Apache Software License, Version 2.0 |
|  | `ring/ring-codec` | 1.3.0 | MIT | The MIT License |
| * | `ring/ring-core` | 1.15.6 | MIT | The MIT License |
| * | `ring/ring-jetty-adapter` | 1.15.6 | MIT | The MIT License |
|  | `tigris/tigris` | 0.1.2 | EPL-1.0 | Eclipse Public License |
