import VerifiedTalmud.Catalog
/-! 115a:3–4. Order the two events on one timeline. A single moment of despair strictly separating a second-party case and a later first-party case requires at least one intervening tick. Simultaneous cases are left open. If the observations are two ticks apart, every strictly intervening time compatible with Rav Yosef’s reading is the middle tick. -/
namespace Talmud.YosefAndTheTimingOfDespair
open Catalog

def paragraph3 : List String := ["איתמר", "גנב", "ומכר", "ואח\"כ", "הוכר", "הגנב", "רב", "משמיה", "דרבי", "חייא", "אמר", "הדין", "עם", "הראשון", "ר'", "יוחנן", "משמיה", "דרבי", "ינאי", "אמר", "הדין", "עם", "השני"]
def paragraph4 : List String := ["אמר", "רב", "יוסף", "לא", "פליגי", "כאן", "לפני", "יאוש", "הדין", "עם", "השני", "כאן", "לאחר", "יאוש", "הדין", "עם", "הראשון"]

def words : List String := paragraph3 ++ paragraph4
def first (event despair : Nat) := despair < event

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["רב", "משמיה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 8).take 2 = ["דרבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 17).take 2 = ["דרבי", "ינאי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 24).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (x d y : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 12 = ["כאן", "לפני", "יאוש", "הדין", "עם", "השני", "כאן", "לאחר", "יאוש", "הדין", "עם", "הראשון"] ∧
     (words.drop 26).take 2 = ["לא", "פליגי"]) ∧
    (x < d → first y d → x+2 ≤ y) := by
  refine ⟨by decide, ?_⟩
  unfold first
  omega

theorem consequence (x d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 3 = ["הדין", "עם", "הראשון"] ∧
     (words.drop 20).take 3 = ["הדין", "עם", "השני"] ∧
     (words.drop 23).take 5 = ["אמר", "רב", "יוסף", "לא", "פליגי"]) ∧
    (x < d → first (x+2) d → d = x+1) := by
  refine ⟨by decide, ?_⟩
  unfold first
  omega

end Talmud.YosefAndTheTimingOfDespair
