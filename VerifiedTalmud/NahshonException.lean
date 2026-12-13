import VerifiedTalmud.Catalog
/-! 48b:6–9. EXCEPTION Compare the application of Judah’s inclusion to Nahshon with the stated exclusion from the northern requirement. -/
namespace Talmud.NahshonException
open Catalog

def included (p subject : Person) := p = «rabbi-yehudah-b-ilai» ∧ subject = «nachshon-ben-aminadav»
def ruledOut (subject : Person) := subject = «nachshon-ben-aminadav»

theorem counterexample : included «rabbi-yehudah-b-ilai» «nachshon-ben-aminadav» ∧ ruledOut «nachshon-ben-aminadav» ∧ ¬included «shimon-bar-yochai» «nachshon-ben-aminadav» := by
  unfold included ruledOut; decide

theorem noTransfer : ¬ (∀ p, included «rabbi-yehudah-b-ilai» p → ¬ruledOut p) := by
  intro h
  exact h «nachshon-ben-aminadav» counterexample.1 counterexample.2.1

end Talmud.NahshonException
