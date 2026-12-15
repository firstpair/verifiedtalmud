import VerifiedTalmud.Catalog
/-! 21a:1–2. Fix the impurity case in the objection. Shortening presupposes a prayer already begun. Under the final answer, Grace after Meals is scriptural even in private while prayer remains rabbinic even with the public. -/
namespace Talmud.BeginningAndShorteningPrayer
open Catalog

def paragraph1 : List String := ["והרי", "תפלה", "דדבר", "שהצבור", "עסוקין", "בו", "ותנן", "היה", "עומד", "בתפלה", "ונזכר", "שהוא", "בעל", "קרי", "לא", "יפסיק", "אלא", "יקצר", "טעמא", "דאתחיל", "הא", "לא", "אתחיל", "לא", "יתחיל"]
def paragraph2 : List String := ["שאני", "תפלה", "דלית", "בה", "מלכות", "שמים", "והרי", "ברכת", "המזון", "לאחריו", "דלית", "בה", "מלכות", "שמים", "ותנן", "על", "המזון", "מברך", "לאחריו", "ואינו", "מברך", "לפניו", "אלא", "ק\"ש", "וברכת", "המזון", "דאורייתא", "ותפלה", "דרבנן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev continueShort (started : Bool) := started
abbrev beginRecital (scriptural _communal : Bool) := scriptural

theorem textualCase (s : Bool) :
    ((words.drop 14).take 4 = ["לא", "יפסיק", "אלא", "יקצר"] ∧
     (words.drop 20).take 5 = ["הא", "לא", "אתחיל", "לא", "יתחיל"]) ∧
    (continueShort s ≠ continueShort false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 40).take 7 = ["על", "המזון", "מברך", "לאחריו", "ואינו", "מברך", "לפניו"] ∧
     (words.drop 47).take 7 = ["אלא", "ק\"ש", "וברכת", "המזון", "דאורייתא", "ותפלה", "דרבנן:"]) ∧
    (beginRecital true false = true ∧ beginRecital false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeginningAndShorteningPrayer
