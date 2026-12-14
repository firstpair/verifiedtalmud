import VerifiedTalmud.Catalog
/-! 101b:12. Model an axis-aligned rectangular support. A four-by-four square fails to fit exactly when the shorter dimension is below four. Compare a narrow support and a square for resting a burden, assuming no exchange between domains. -/
namespace Talmud.DimiFourByFour
open Catalog

def words : List String := ["ושמעת", "מינה", "מדרבנן", "איתא", "לדרב", "דימי", "דכי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "מקום", "שאין", "בו", "ארבעה", "על", "ארבעה", "מותר", "לבני", "רשות", "הרבים", "ולבני", "רשות", "היחיד", "לכתף", "עליו", "ובלבד", "שלא", "יחליפו:"]

def smallSupport (w h : Nat) : Prop := ¬ (4 ≤ w ∧ 4 ≤ h)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 5).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w h : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 10 = ["רב", "דימי", "א\"ר", "יוחנן", "מקום", "שאין", "בו", "ארבעה", "על", "ארבעה"]) ∧
    (smallSupport w h ↔ min w h < 4) := by
  refine ⟨by decide, ?_⟩
  unfold smallSupport
  omega

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 12 = ["מותר", "לבני", "רשות", "הרבים", "ולבני", "רשות", "היחיד", "לכתף", "עליו", "ובלבד", "שלא", "יחליפו:"]) ∧
    (2*8 = 4*4 ∧ smallSupport 2 8 ∧ ¬ smallSupport 4 4) := by
  refine ⟨by decide, ?_⟩
  unfold smallSupport
  decide

end Talmud.DimiFourByFour
