import VerifiedTalmud.Catalog
/-! 69a:12–14. Number the ten categories in order. Compare membership in the three explicit groups without imposing transitivity. Abba Shaul’s alternative term names the first category. Fix collection from the market and vary knowledge of the mother. -/
namespace Talmud.OverlappingLineageGroupsFromBabylonia
open Catalog

def paragraph12 : List String := ["מתני׳", "עשרה", "יוחסים", "עלו", "מבבל", "כהני", "לויי", "ישראלי", "חללי", "גירי", "וחרורי", "ממזירי", "נתיני", "שתוקי", "ואסופי"]
def paragraph13 : List String := ["כהני", "לויי", "וישראלי", "מותרין", "לבא", "זה", "בזה", "לויי", "ישראלי", "חללי", "גירי", "וחרורי", "מותרין", "לבא", "זה", "בזה"]
def paragraph14 : List String := ["גירי", "וחרורי", "ממזירי", "ונתיני", "שתוקי", "ואסופי", "כולם", "מותרין", "לבא", "זה", "בזה", "ואלו", "הם", "שתוקי", "כל", "שהוא", "מכיר", "את", "אמו", "ואינו", "מכיר", "את", "אביו", "אסופי", "כל", "שנאסף", "מן", "השוק", "ואינו", "מכיר", "לא", "את", "אביו", "ולא", "אמו", "אבא", "שאול", "היה", "קורא", "לשתוקי", "בדוקי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev listedTogether (a b : Nat) := (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3) ∨ (2 ≤ a ∧ a ≤ 6 ∧ 2 ≤ b ∧ b ≤ 6) ∨ (5 ≤ a ∧ a ≤ 10 ∧ 5 ≤ b ∧ b ≤ 10)
abbrev shetuki (mother father : Bool) := mother && !father
abbrev foundling (collected mother father : Bool) := collected && !mother && !father

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 66).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 1).take 4 = ["עשרה", "יוחסים", "עלו", "מבבל"] ∧
     (words.drop 15).take 7 = ["כהני", "לויי", "וישראלי", "מותרין", "לבא", "זה", "בזה"] ∧
     (words.drop 31).take 11 = ["גירי", "וחרורי", "ממזירי", "ונתיני", "שתוקי", "ואסופי", "כולם", "מותרין", "לבא", "זה", "בזה"]) ∧
    ((listedTogether 1 n ∧ listedTogether n 5 ↔ n = 2 ∨ n = 3) ∧ ¬ listedTogether 1 5) := by
  refine ⟨by decide, ?_⟩
  unfold listedTogether
  omega

theorem consequence (m : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 47).take 7 = ["מכיר", "את", "אמו", "ואינו", "מכיר", "את", "אביו"] ∧
     (words.drop 54).take 5 = ["אסופי", "כל", "שנאסף", "מן", "השוק"] ∧
     (words.drop 66).take 6 = ["אבא", "שאול", "היה", "קורא", "לשתוקי", "בדוקי"]) ∧
    (shetuki m false ≠ foundling true m false ∧ (shetuki m false || foundling true m false) = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OverlappingLineageGroupsFromBabylonia
