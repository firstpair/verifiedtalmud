import VerifiedTalmud.Catalog
/-! 43a:9–10. The flag marks an ox that is stoned; an ox that killed without intent is not stoned, so nothing is paid. The first flag marks a killing with intent; the second selects Rabba, who ties the ransom to the stoning of the ox. -/
namespace Talmud.OxKillsWithoutIntent
open Catalog

def paragraph9 : List String := ["אמר", "ר\"ש", "בן", "לקיש", "שור", "שהמית", "את", "העבד", "שלא", "בכוונה", "פטור", "משלשים", "שקלים", "שנאמר", "(שמות", "כא,", "לב)", "כסף", "שלשים", "שקלים", "יתן", "לאדוניו", "והשור", "יסקל", "כל", "זמן", "שהשור", "בסקילה", "הבעלים", "משלמין", "שלשים", "שקלים", "אין", "השור", "בסקילה", "אין", "הבעלים", "משלמין", "שלשים", "שקלים"]
def paragraph10 : List String := ["אמר", "רבה", "שור", "שהמית", "בן", "חורין", "שלא", "בכוונה", "פטור", "מכופר", "שנאמר", "(שמות", "כא,", "כט)", "השור", "יסקל", "וגם", "בעליו", "יומת", "אם", "כופר", "יושת", "עליו", "כל", "זמן", "שהשור", "בסקילה", "בעלים", "משלמין", "כופר", "אין", "השור", "בסקילה", "אין", "בעלים", "משלמין", "כופר"]

def words : List String := paragraph9 ++ paragraph10
abbrev owes (stoned : Bool) (shekels : Nat) : Nat := if stoned then shekels else 0
abbrev ransomDue (intentional rabba : Bool) : Bool := intentional || !rabba

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לקיש"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 41).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 5 = ["כסף", "שלשים", "שקלים", "יתן", "לאדוניו"]) ∧
    (owes true 30 = 30 ∧ owes false 30 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 42).take 8 = ["שור", "שהמית", "בן", "חורין", "שלא", "בכוונה", "פטור", "מכופר"]) ∧
    (ransomDue i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OxKillsWithoutIntent
