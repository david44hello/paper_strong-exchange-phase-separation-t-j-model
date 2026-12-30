# Cryptographic Timestamp Proof — paper_strong-exchange-phase-separation-t-j-model (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-exchange-phase-separation-t-j-model (v3)`
- **Proof Package Generated:** `2026-12-30 22:25:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2c165cd76a82f48ec3c7d3c9a461c7f8f0ffc35410feb7f522bbb4dc0ac1fd88`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 22:25:06 UTC** (signed by DigiCert, serial `0xA8AB7191CC9509AC9F8F6D05503BAA34`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 22:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_exchange_t_j_model_v3.pdf` | 499,819 | `6fd27ff4e17d9e4bfca67a3e300866d3f5f5103f9db6ce23b7e5e84d3bcb74d7` |
| `strong_exchange_t_j_model_v3.tex` | 91,765 | `3012fce6b1cc5ca9d552341694ee04e076f3aa1629d0994b5c26c92bacaff167` |
| `strong_exchange_t_j_model_v3_source.zip` | 22,902 | `ad52011e7223a525453dca0f91878e89c5b2c4ea7dedb49822b0c930a0cd29c9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2c165cd76a82f48ec3c7d3c9a461c7f8f0ffc35410feb7f522bbb4dc0ac1fd88`) at **`2026-12-30 22:25:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_exchange_t_j_model_v3.pdf.tsr` certifies `strong_exchange_t_j_model_v3.pdf` (SHA-256 `6fd27ff4e17d9e4bfca67a3e300866d3f5f5103f9db6ce23b7e5e84d3bcb74d7`) at **`2026-12-30 22:25:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2c165cd76a82f48ec3c7d3c9a461c7f8f0ffc35410feb7f522bbb4dc0ac1fd88`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_exchange_t_j_model_v3.pdf.ots` certifies `strong_exchange_t_j_model_v3.pdf` (SHA-256 `6fd27ff4e17d9e4bfca67a3e300866d3f5f5103f9db6ce23b7e5e84d3bcb74d7`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25811119
- **GitHub:** https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25811119`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-exchange-phase-separation-t-j-model (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_exchange_t_j_model_v3.pdf` and `strong_exchange_t_j_model_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
