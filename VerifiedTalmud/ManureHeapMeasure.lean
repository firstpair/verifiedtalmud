import VerifiedTalmud.Catalog
/-! 4b:10–11. The flag records that the work looks like hoeing. The passage asks whether Rabbi Elazar ben Azarya holds this rule consistently. Let d be the depth and h the height of the heap in handbreadths. Either measure of three suffices. -/
namespace Talmud.ManureHeapMeasure
open Catalog

def paragraph10 : List String := ["אמימר", "מתני", "לה", "מפני", "שנראה", "כעודר", "וקשיא", "ליה", "דרבי", "אלעזר", "בן", "עזריה", "אדר'", "אלעזר", "בן", "עזריה", "ומי", "אמר", "ר'", "אלעזר", "בן", "עזריה", "כל", "שנראה", "כעודר", "אסור"]
def paragraph11 : List String := ["ורמינהי", "עושה", "אדם", "את", "זבלו", "אוצר", "ר'", "מאיר", "אוסר", "עד", "שיעמיק", "שלשה", "טפחים", "או", "עד", "שיגביה", "ג'", "טפחים", "היה", "לו", "דבר", "מועט", "מוסיף", "עליו", "והולך"]

def words : List String := paragraph10 ++ paragraph11
abbrev barred (looksLikeHoeing : Bool) := looksLikeHoeing

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 9).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-meir» then decide ((words.drop 33).take 1 = ["מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 4 = ["כל", "שנראה", "כעודר", "אסור"]) ∧
    (barred a = barred b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d h : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 4 = ["עד", "שיעמיק", "שלשה", "טפחים"]) ∧
    ((3 ≤ d ∨ 3 ≤ h) ↔ ¬ (d < 3 ∧ h < 3)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ManureHeapMeasure
