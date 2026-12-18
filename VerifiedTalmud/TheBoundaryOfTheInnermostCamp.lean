import VerifiedTalmud.Catalog
/-! 107b:10–11. Test only the distinct liability for acting outside. The southern half remains within the courtyard even when the particular offering requires the north. The Levite camp already lies beyond the relevant boundary. Classify the locations by their relation to the innermost camp. -/
namespace Talmud.TheBoundaryOfTheInnermostCamp
open Catalog

def paragraph10 : List String := ["ת\"ר", "(במחנה", "יכול", "השוחט", "עולה", "בדרום", "יהא", "חייב", "ת\"ל", "אל)", "מחוץ", "למחנה"]
def paragraph11 : List String := ["יכול", "חוץ", "לשלש", "מחנות", "[ת\"ל", "(ויקרא", "יז,", "ג)", "או", "עז", "במחנה]", "(מנין", "אף", "במחנה", "לוייה", "ת\"ל", "במחנה)"]

def words : List String := paragraph10 ++ paragraph11
inductive Place1352 where
  | north | south | levite | israelite | beyond
  deriving DecidableEq
open Place1352
abbrev outside1352 (p : Place1352) := p ≠ north ∧ p ≠ south

theorem textualCase  :
    ((words.drop 2).take 6 = ["יכול", "השוחט", "עולה", "בדרום", "יהא", "חייב"] ∧
     (words.drop 10).take 2 = ["מחוץ", "למחנה"]) ∧
    (¬ outside1352 south ∧ ¬ outside1352 north) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Place1352) :
    ((words.drop 12).take 4 = ["יכול", "חוץ", "לשלש", "מחנות"] ∧
     (words.drop 24).take 3 = ["אף", "במחנה", "לוייה"]) ∧
    (outside1352 p ↔ p = levite ∨ p = israelite ∨ p = beyond) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheBoundaryOfTheInnermostCamp
