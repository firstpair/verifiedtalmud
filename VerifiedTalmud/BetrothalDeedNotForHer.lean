import VerifiedTalmud.Catalog
/-! 48a:9. Betrothal is compared to divorce. A bill of divorce must be written for her sake. Betrothal by deed is compared to betrothal by money. Money needs no such intent. -/
namespace Talmud.BetrothalDeedNotForHer
open Catalog

def words : List String := ["ואיבעית", "אימא", "כגון", "שכתבו", "שלא", "לשמה", "ובדר\"ל", "קמיפלגי", "דבעי", "ר\"ל", "שטר", "אירוסין", "שכתבו", "שלא", "לשמה", "מהו", "הויה", "ליציאה", "מקשינן", "מה", "יציאה", "בעינן", "לשמה", "אף", "הויה", "נמי", "בעינן", "לשמה", "או", "דלמא", "הויות", "להדדי", "מקשינן", "מה", "הויה", "דכסף", "לא", "בעינן", "לשמה", "אף", "הויה", "דשטר", "לא", "בעינן", "לשמה"]

abbrev validDeed (forHerSake likeDivorce : Bool) := forHerSake || !likeDivorce
abbrev needsIntent (byDeed likeMoney : Bool) := byDeed && !likeMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["דבעי", "ר\"ל"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 9 = ["מה", "יציאה", "בעינן", "לשמה", "אף", "הויה", "נמי", "בעינן", "לשמה"]) ∧
    (validDeed f d = false ↔ f = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 12 = ["מה", "הויה", "דכסף", "לא", "בעינן", "לשמה", "אף", "הויה", "דשטר", "לא", "בעינן", "לשמה"]) ∧
    (needsIntent b m = true ↔ b = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.BetrothalDeedNotForHer
