import VerifiedTalmud.Catalog
/-! 96a:17–18. Assume six loaves in a stack, as in the arrangement of the showbread. Let h count half-handbreadths, so thirty of them make fifteen handbreadths. Use the same six loaves with h in whole handbreadths. -/
namespace Talmud.ShowbreadTableHeight
open Catalog

def paragraph17 : List String := ["השולחן", "ארכו", "עשרה:"]
def paragraph18 : List String := ["אמר", "ר'", "יוחנן", "לדברי", "האומר", "טפחיים", "ומחצה", "כופל", "נמצא", "שלחן", "מקדש", "חמשה", "עשר", "טפחים", "למעלה", "לדברי", "האומר", "טפחיים", "כופל", "נמצא", "שלחן", "מקדש", "שנים", "עשר", "טפחים", "למעלה"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["השולחן", "ארכו", "עשרה:"] ∧
     (words.drop 14).take 4 = ["חמשה", "עשר", "טפחים", "למעלה"]) ∧
    (h = 5 → 6*h = 30) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 9 = ["טפחיים", "כופל", "נמצא", "שלחן", "מקדש", "שנים", "עשר", "טפחים", "למעלה"]) ∧
    (h = 2 → 6*h = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShowbreadTableHeight
