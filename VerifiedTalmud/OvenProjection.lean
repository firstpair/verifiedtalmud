import VerifiedTalmud.Catalog
/-! 20b:7. Use one wall as a reference line for both distances. Measure the difference on the wall side. -/
namespace Talmud.OvenProjection
open Catalog

def words : List String := ["ואת", "התנור", "שלשה", "מן", "הכליא", "שהן", "ארבעה", "מן", "השפה:", "אמר", "אביי", "שמע", "מינה", "כליא", "דתנור", "טפח"]

def read : Option String → Option Nat
  | some "שלשה" => some 3
  | some "ארבעה" => some 4
  | _ => none
def fits (p : Person) (protrusion : Nat) :=
  p = «abaye» ∧ ∃ base rim, read words[2]? = some base ∧ read words[6]? = some rim ∧ base + protrusion = rim
theorem offset (n : Nat) : fits «abaye» n ↔ n = 1 := by
  simp [fits,words,read]; omega
theorem translate (k n : Nat) : fits «abaye» n ↔ (3+k)+n = 4+k := by rw [offset]; omega

end Talmud.OvenProjection
