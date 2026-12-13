import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 101b:6-8. Yehuda interprets thirty days as advance notice. The Gemara counts even a single notice day inside the rainy season.
MODEL: Open-ended tenancy under the thirty-day rule. Use days before the start of the season. No claim about the separate twelve-month rule.
-/
namespace Talmud.RainyNotice
open Catalog

def late (v : Person) (notice start : Nat) :=
  v=«rav-yehudah-b-yechezkel» ∧ start<notice+30

theorem last (n s : Nat) :
    ¬late «rav-yehudah-b-yechezkel» n s ∧ late «rav-yehudah-b-yechezkel» (n+1) s ↔ n+30=s := by
  simp [late]; omega

theorem margin (n s d : Nat) :
    (∀ i, i≤d → ¬late «rav-yehudah-b-yechezkel» (n+i) s) ↔ n+30+d≤s := by
  simp [late]; constructor
  · intro k; have a:=k d (by omega); omega
  · intros; omega

end Talmud.RainyNotice
