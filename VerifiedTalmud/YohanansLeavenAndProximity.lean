import VerifiedTalmud.Catalog
/-! 63b:7. Hold all other conditions fixed. The proposed explanation concerns a prohibition applying wherever the leaven is located. As in the hypothetical of 63b:8, vary the bread rule alone. Use present but distant items as the test case. -/
namespace Talmud.YohanansLeavenAndProximity
open Catalog

def words : List String := ["אמרי", "לעולם", "בעל", "בסמוך", "קא", "מיפלגי", "וצריכא", "דאי", "איפליגו", "לענין", "חמץ", "הוה", "אמינא", "בההוא", "הוא", "דקאמר", "רבי", "יוחנן", "דלא", "בעינן", "על", "בסמוך", "משום", "דאיסור", "הוא", "וכל", "היכא", "דאיתיה", "איתיה"]

abbrev teacher := «rabbi-yochanan-b-napacha»
abbrev counts (nearRequired present nearby : Bool) := present && (!nearRequired || nearby)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 6 = ["רבי", "יוחנן", "דלא", "בעינן", "על", "בסמוך"] ∧
     (words.drop 25).take 4 = ["וכל", "היכא", "דאיתיה", "איתיה"]) ∧
    (teacher = «rabbi-yochanan-b-napacha» ∧ (counts false p n ≠ counts true p n ↔ p = true ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["דאי", "איפליגו", "לענין", "חמץ", "הוה", "אמינא"]) ∧
    (((counts false true false, counts b true false) = (true,true)) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YohanansLeavenAndProximity
