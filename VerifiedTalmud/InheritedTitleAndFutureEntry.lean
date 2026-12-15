import VerifiedTalmud.Catalog
/-! 119b:2–4. Fix ancestral title and separate transmission to descendants from realization by the current generation. Model the pronoun contrast with the earlier generation outside and the next entering. Vary only title in this comparison. -/
namespace Talmud.InheritedTitleAndFutureEntry
open Catalog

def paragraph2 : List String := ["ואי", "סלקא", "דעתך", "ארץ", "ישראל", "מוחזקת", "מאי", "קא", "מסתפקא", "ליה"]
def paragraph3 : List String := ["היא", "גופה", "קא", "מסתפקא", "ליה", "דכתיב", "(שמות", "ו,", "ח)", "ונתתי", "אותה", "לכם", "מורשה", "אני", "ה'", "ירושה", "היא", "לכם", "מאבותיכם", "או", "דלמא", "שמורישין", "ואינן", "יורשין"]
def paragraph4 : List String := ["ופשטו", "ליה", "תרוייהו", "ירושה", "לכם", "מאבותיכם", "ומורישין", "ואינן", "יורשין", "והיינו", "דכתיב", "(שמות", "טו,", "יז)", "תביאמו", "ותטעמו", "בהר", "נחלתך", "תביאנו", "לא", "נאמר", "אלא", "תביאמו", "מלמד", "שמתנבאין", "ואינן", "יודעין", "מה", "מתנבאין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev transmits (title heirs : Bool) := title && heirs
abbrev realized (title enters : Bool) := title && enters

theorem textualCase (h e : Bool) :
    ((words.drop 3).take 3 = ["ארץ", "ישראל", "מוחזקת"] ∧
     (words.drop 25).take 9 = ["ירושה", "היא", "לכם", "מאבותיכם", "או", "דלמא", "שמורישין", "ואינן", "יורשין"]) ∧
    (transmits true h = true ∧ realized true e = false ↔ h = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (t : Bool) :
    ((words.drop 34).take 3 = ["ופשטו", "ליה", "תרוייהו"] ∧
     (words.drop 52).take 5 = ["תביאנו", "לא", "נאמר", "אלא", "תביאמו"]) ∧
    (realized t false = false ∧ realized (transmits t true) true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InheritedTitleAndFutureEntry
