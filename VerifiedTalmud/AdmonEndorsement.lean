import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:1:7. Rav Hananel transmits a statement through Rav about Admon's seven rulings. Isaac bar Haqula's report gives an endorsement test.
MODEL: Test two readings of the negative statement, none versus not all. Use the Hebrew רבן גמליאל, as also at 13:4:1.
-/
namespace Talmud.AdmonEndorsement
open Catalog

def test (v : Person) (followed signedOff : Nat) : Prop :=
  if v = «rebbi-isaac-b-haqula» then signedOff ≤ followed
  else followed = 0

theorem compatibility (e : Nat) :
    (∃ n, test «rav-chananel» n e ∧ test «rebbi-isaac-b-haqula» n e) ↔ e = 0 := by
  simp [test, «rav-chananel», «rebbi-isaac-b-haqula»]

theorem weakerReading (e : Nat) :
    (∃ n, n < 7 ∧ test «rebbi-isaac-b-haqula» n e) ↔ e < 7 := by
  simp [test]
  constructor
  · rintro ⟨n,h,q⟩; omega
  · intro h; exact ⟨e,h,Nat.le_refl _⟩

theorem oneCase (n : Nat) (h : test «rebbi-isaac-b-haqula» n 1) :
    ¬ test «rav-chananel» n 1 := by
  simp [test, «rav-chananel», «rebbi-isaac-b-haqula»] at *
  omega

end Talmud.AdmonEndorsement
