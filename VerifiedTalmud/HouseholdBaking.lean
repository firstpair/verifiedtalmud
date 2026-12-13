import VerifiedTalmud.Catalog
/-! 58b:2–3. NARRATIVE The English counts cooks. Count shifts in the reported household, without inferring a number of distinct workers or loaves. -/
namespace Talmud.HouseholdBaking
open Catalog

def shifts (speaker host : Person) (days nights : Nat) :=
  if speaker = «rav-chisda» ∧ host = «rabbi-chana-b-chanilai» then 60 * days + 60 * nights else 0

theorem cycles (n : Nat) : shifts «rav-chisda» «rabbi-chana-b-chanilai» n n = 120 * n := by
  simp [shifts]
  omega

theorem infer (d n : Nat) : shifts «rav-chisda» «rabbi-chana-b-chanilai» d n = 120 ∧ d = n ↔ d = 1 ∧ n = 1 := by
  simp [shifts]
  omega

theorem lostDistinction (d n : Nat) :
    shifts «rav-chisda» «rabbi-chana-b-chanilai» d n = shifts «rav-chisda» «rabbi-chana-b-chanilai» (d+n) 0 := by
  simp [shifts]
  omega

end Talmud.HouseholdBaking
