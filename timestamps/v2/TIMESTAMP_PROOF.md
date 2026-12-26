# Cryptographic Timestamp Proof — paper_strong-exchange-phase-separation-t-j-model (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-exchange-phase-separation-t-j-model (v2)`
- **Proof Package Generated:** `2026-12-26 01:15:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `72eb93485d2aed492324d39872c6ff7e523c08902343b3dfa1e3cb7f754144fa`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 01:15:22 UTC** (signed by DigiCert, serial `0xACD506B9A56B15E202A6CCDF06188C51`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 01:15 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_exchange_t_j_model_v2.pdf` | 403,873 | `bcf4468edf2c26e560defb2cb7d58b462d2be8d829c39bbbcfb7bec3ecef44da` |
| `strong_exchange_t_j_model_v2.tex` | 28,847 | `a21da23bba83b3f974a0f2c54b66dd98b1b48b2b21b01b9c144aca32100dd2fe` |
| `strong_exchange_t_j_model_v2_source.zip` | 10,473 | `9537fb08438d2032af9b0d3e14018705c2ec831c3d41559b107ed7e5cd63eb74` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `72eb93485d2aed492324d39872c6ff7e523c08902343b3dfa1e3cb7f754144fa`) at **`2026-12-26 01:15:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_exchange_t_j_model_v2.pdf.tsr` certifies `strong_exchange_t_j_model_v2.pdf` (SHA-256 `bcf4468edf2c26e560defb2cb7d58b462d2be8d829c39bbbcfb7bec3ecef44da`) at **`2026-12-26 01:15:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `72eb93485d2aed492324d39872c6ff7e523c08902343b3dfa1e3cb7f754144fa`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_exchange_t_j_model_v2.pdf.ots` certifies `strong_exchange_t_j_model_v2.pdf` (SHA-256 `bcf4468edf2c26e560defb2cb7d58b462d2be8d829c39bbbcfb7bec3ecef44da`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643705
- **GitHub:** https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643705`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-exchange-phase-separation-t-j-model (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_exchange_t_j_model_v2.pdf` and `strong_exchange_t_j_model_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
