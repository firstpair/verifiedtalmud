import VerifiedTalmud.Catalog
/-! 3b:4–6. Compare a physical indication with the shared rule when both designations are meal offerings. Within that class the latter covers even a difference undetectable from the act. Test only the textual basis for the exception. A common physical act cannot extend the wording to a slaughtered offering, whether actual or intended. -/
namespace Talmud.OneTorahForMealOfferings
open Catalog

def paragraph4 : List String := ["והא", "תנא", "מפני", "שמעשיה", "מוכיחין", "עליה", "קאמר", "הכי", "קאמר", "אע\"ג", "דמחשבה", "דלא", "מינכרא", "היא", "ותיפסל", "וזאת", "תורת", "המנחה", "תורה", "אחת", "לכל", "המנחות"]
def paragraph5 : List String := ["ומאי", "אבל", "בזבחים", "אינו", "כן"]
def paragraph6 : List String := ["אע\"ג", "דשחיטה", "אחת", "לכולן", "וזאת", "תורת", "המנחה", "וזבח", "לא", "כתיב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def context3bp2 : List String := ["רבא", "אמר", "ל\"ק", "כאן", "בקומץ", "מנחה", "לשום", "מנחה", "כאן", "בקומץ", "מנחה", "לשום", "זבח"]
def sharesRule (actualMeal intendedMeal : Bool) := actualMeal && intendedMeal
def inferred (physical makesClear actual intended : Bool) :=
  if physical then makesClear else sharesRule actual intended
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context3bp2.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (distinct : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["מפני", "שמעשיה", "מוכיחין", "עליה", "קאמר"] ∧
     (words.drop 9).take 6 = ["אע\"ג", "דמחשבה", "דלא", "מינכרא", "היא", "ותיפסל"] ∧
     (words.drop 18).take 4 = ["תורה", "אחת", "לכל", "המנחות"]) ∧
    (((context3bp2.drop 3).take 10 = ["כאן", "בקומץ", "מנחה", "לשום", "מנחה", "כאן", "בקומץ", "מנחה", "לשום", "זבח"]) ∧ (inferred true distinct true true ≠ inferred false distinct true true ↔ distinct = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases distinct <;> decide

theorem consequence (same intended actual : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["ומאי", "אבל", "בזבחים", "אינו", "כן"] ∧
     (words.drop 27).take 10 = ["אע\"ג", "דשחיטה", "אחת", "לכולן", "וזאת", "תורת", "המנחה", "וזבח", "לא", "כתיב"]) ∧
    (((context3bp2.drop 3).take 10 = ["כאן", "בקומץ", "מנחה", "לשום", "מנחה", "כאן", "בקומץ", "מנחה", "לשום", "זבח"]) ∧ (inferred false same false intended = false ∧ inferred false same actual false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases same <;> cases intended <;> cases actual <;> decide

end Talmud.OneTorahForMealOfferings
