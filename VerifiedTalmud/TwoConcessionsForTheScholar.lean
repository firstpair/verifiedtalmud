import VerifiedTalmud.Catalog
/-! 38b:25–26. Compare sitting with standing and phylacteries with a Torah scroll. Test permission at the outset, leaving retrospective validity open. Use the aligned reading of the language clause. This model records only the forms expressly licensed here. -/
namespace Talmud.TwoConcessionsForTheScholar
open Catalog

def paragraph25 : List String := ["שבועה", "מעומד", "תלמיד", "חכם", "מיושב", "שבועה", "בספר", "תורה", "תלמיד", "חכם", "לכתחלה", "בתפלין"]
def paragraph26 : List String := ["ת\"ר", "שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"]

def words : List String := paragraph25 ++ paragraph26
abbrev form1465 (scholar seated tefillin : Bool) := (scholar || !seated) && (scholar || !tefillin)
abbrev oath1465 (scholar seated tefillin spoken : Bool) := form1465 scholar seated tefillin && spoken

theorem textualCase (s t : Bool) :
    ((words.drop 0).take 12 = ["שבועה", "מעומד", "תלמיד", "חכם", "מיושב", "שבועה", "בספר", "תורה", "תלמיד", "חכם", "לכתחלה", "בתפלין"]) ∧
    (form1465 true s t ≠ form1465 false s t ↔ s = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (l : Bool) :
    ((words.drop 13).take 6 = ["שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"]) ∧
    (oath1465 true true true l = oath1465 false false false l ∧ oath1465 true true true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoConcessionsForTheScholar
