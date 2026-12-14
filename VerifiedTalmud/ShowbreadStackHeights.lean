import VerifiedTalmud.Catalog
/-! 87b:17. Measure in half handbreadths, so the fold is five. Six loaves in a stack is assumed from outside this paragraph. With a fold of two handbreadths, four half handbreadths, six loaves give twelve handbreadths. -/
namespace Talmud.ShowbreadStackHeights
open Catalog

def words : List String := ["אמר", "ליה", "אינו", "מקדש", "איני", "והאמר", "רבי", "יוחנן", "לדברי", "האומר", "טפחיים", "ומחצה", "קופל", "נמצא", "שלחן", "מקדש", "חמשה", "עשר", "טפח", "למעלה", "לדברי", "האומר", "טפחיים", "קופל", "נמצא", "שלחן", "מקדש", "י\"ב", "טפח", "למעלה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 12 = ["לדברי", "האומר", "טפחיים", "ומחצה", "קופל", "נמצא", "שלחן", "מקדש", "חמשה", "עשר", "טפח", "למעלה"]) ∧
    (f = 5 → 6 * f = 30 ∧ 30 = 2 * 15) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["לדברי", "האומר", "טפחיים", "קופל", "נמצא", "שלחן", "מקדש"]) ∧
    (f = 4 → 6 * f = 24 ∧ 24 = 2 * 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShowbreadStackHeights
