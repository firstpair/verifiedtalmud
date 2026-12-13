import VerifiedTalmud.Catalog
/-! 48a:5. Measure the award in half-units so odd amounts remain exact. -/
namespace Talmud.TarfonPermissionDamages
open Catalog

def words : List String := ["אמרי", "הא", "מני", "ר'", "טרפון", "היא", "דאמר", "משונה", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם", "ברשות", "הויא", "לה", "קרן", "בחצר", "הניזק", "ומשלם", "נזק", "שלם", "שלא", "ברשות", "הויא", "לה", "קרן", "ברה\"ר", "ולא", "משלמא", "אלא", "חצי", "נזק:"]

def twiceAward (p : Person) (permission : Bool) (damage : Nat) :=
  if p = «rabbi-tarfon» then if permission then 2*damage else damage else 0
theorem ratio (d : Nat) : twiceAward «rabbi-tarfon» true d = 2 * twiceAward «rabbi-tarfon» false d := by simp [twiceAward]
theorem change (d : Nat) : twiceAward «rabbi-tarfon» true d > twiceAward «rabbi-tarfon» false d ↔ 0 < d := by
  simp [twiceAward]; omega
theorem equality (d : Nat) (a b : Bool) : twiceAward «rabbi-tarfon» a d = twiceAward «rabbi-tarfon» b d ↔ d = 0 ∨ a = b := by
  cases a <;> cases b <;> simp [twiceAward] <;> omega

end Talmud.TarfonPermissionDamages
