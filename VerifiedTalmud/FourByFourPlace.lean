import VerifiedTalmud.Catalog
/-! 87a:18. Measure both dimensions in handbreadths. A place is small when it fails to reach four in at least one dimension. The permission Rav Dimi reports in Rabbi Yoḥanan’s name concerns such a place. The condition against exchanging is not modeled. -/
namespace Talmud.FourByFourPlace
open Catalog

def words : List String := ["והא", "כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "מקום", "שאין", "בו", "ארבעה", "על", "ארבעה", "מותר", "לבני", "רשות", "היחיד", "ולבני", "רשות", "הרבים", "לכתף", "עליו", "ובלבד", "שלא", "יחליפו"]

def small (l w : Nat) := l < 4 ∨ w < 4

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l w : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["מקום", "שאין", "בו", "ארבעה", "על", "ארבעה"]) ∧
    (small l w ↔ ¬ (4 ≤ l ∧ 4 ≤ w)) := by
  refine ⟨by decide, ?_⟩
  unfold small
  omega

theorem consequence (l w : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["לכתף", "עליו", "ובלבד", "שלא", "יחליפו"]) ∧
    (l < 4 → small l w) := by
  refine ⟨by decide, ?_⟩
  unfold small
  omega

end Talmud.FourByFourPlace
