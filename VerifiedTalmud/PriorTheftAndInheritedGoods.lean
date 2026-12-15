import VerifiedTalmud.Catalog
/-! 112a:11–13. Assume the borrowed cow is first misappropriated at the Sabbath act. Compare an obligation incurred strictly earlier. Distinguish goods left intact from food the father already fed them. The age distinction concerns the former. -/
namespace Talmud.PriorTheftAndInheritedGoods
open Catalog

def paragraph11 : List String := ["דא\"ר", "פפא", "היתה", "פרה", "גנובה", "לו", "וטבחה", "בשבת", "חייב", "שכבר", "חייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "שבת", "היתה", "פרה", "שאולה", "לו", "וטבחה", "בשבת", "פטור", "שאיסור", "שבת", "ואיסור", "גניבה", "באין", "כאחד"]
def paragraph12 : List String := ["ת\"ר", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזילה", "אשר", "גזל", "מה", "ת\"ל", "אשר", "גזל", "יחזיר", "כעין", "שגזל"]
def paragraph13 : List String := ["מכאן", "אמרו", "הגוזל", "ומאכיל", "את", "בניו", "פטורין", "מלשלם", "הניח", "לפניהם", "בין", "גדולים", "בין", "קטנים", "חייבין", "משום", "סומכוס", "אמרו", "גדולים", "חייבין", "קטנים", "פטורין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev earlierDebt (theft sabbath : Nat) := theft < sabbath
abbrev heirs (present adult sumkhos : Bool) := present && (adult || !sumkhos)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["דא\"ר", "פפא"]) else
  if p = «sumkhos» then decide ((words.drop 62).take 1 = ["סומכוס"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 0).take 9 = ["דא\"ר", "פפא", "היתה", "פרה", "גנובה", "לו", "וטבחה", "בשבת", "חייב"] ∧
     (words.drop 17).take 7 = ["היתה", "פרה", "שאולה", "לו", "וטבחה", "בשבת", "פטור"]) ∧
    (t < s → earlierDebt t s ∧ ¬ earlierDebt s s) := by
  refine ⟨by decide, ?_⟩
  simp [earlierDebt]

theorem consequence (p a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 43).take 3 = ["יחזיר", "כעין", "שגזל"] ∧
     (words.drop 48).take 6 = ["הגוזל", "ומאכיל", "את", "בניו", "פטורין", "מלשלם"] ∧
     (words.drop 61).take 7 = ["משום", "סומכוס", "אמרו", "גדולים", "חייבין", "קטנים", "פטורין"]) ∧
    (heirs p a true ≠ heirs p a false ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PriorTheftAndInheritedGoods
