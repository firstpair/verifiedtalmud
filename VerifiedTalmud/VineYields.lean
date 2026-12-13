import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111b:21. Hiyya bar Adda reports three equal harvests with one, two and three clusters per jug. See 111b:20 for the identity of the speaker.
MODEL: Exact groups with no partial jugs. The scale factor gives blocks of six clusters per day. No claim about the cause of the decline or the unharvested portion.
-/
namespace Talmud.VineYields
open Catalog

def jugs (v : Person) (perDay : Nat) :=
  if v = «rav-chiya-b-adda» then perDay + perDay/2 + perDay/3 else 0

theorem total (k : Nat) : jugs «rav-chiya-b-adda» (6*k) = 11*k := by
  simp [jugs]
  omega

theorem inverse (n : Nat) : jugs «rav-chiya-b-adda» n = 550 ↔ n = 300 := by
  simp [jugs]
  omega

theorem earlyMajority (k : Nat) (h : 0 < k) :
    jugs «rav-chiya-b-adda» (6*k) - 6*k < 6*k := by
  rw [total]
  omega

theorem exactly (n : Nat) :
    6 * jugs «rav-chiya-b-adda» n = 11*n ↔ n%6 = 0 := by
  simp [jugs]
  omega

end Talmud.VineYields
