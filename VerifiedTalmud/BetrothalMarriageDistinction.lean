import VerifiedTalmud.Catalog
/-! 59a:1–2. Compare the two alternatives in the cited answer, holding all other requirements fixed. The stage flag distinguishes marriage from betrothal. The stated classification recovers the stage even if the modes differ. -/
namespace Talmud.BetrothalMarriageDistinction
open Catalog

def paragraph1 : List String := ["מהו", "בתר", "נישואין", "אזלינן", "או", "בתר", "אירוסין", "אזלינן"]
def paragraph2 : List String := ["א\"ל", "תניתוה", "נתארמלו", "או", "נתגרשו", "מן", "הנשואין", "פסולות", "מן", "האירוסין", "כשרות"]

def words : List String := paragraph1 ++ paragraph2
abbrev fit (married divorced : Bool) := married = false ∧ (divorced = true ∨ divorced = false)

theorem textualCase (m : Bool) :
    ((words.drop 10).take 3 = ["נתארמלו", "או", "נתגרשו"] ∧
     (words.drop 13).take 6 = ["מן", "הנשואין", "פסולות", "מן", "האירוסין", "כשרות"]) ∧
    (fit m true ↔ fit m false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b x y : Bool) :
    ((words.drop 1).take 3 = ["בתר", "נישואין", "אזלינן"] ∧
     (words.drop 13).take 6 = ["מן", "הנשואין", "פסולות", "מן", "האירוסין", "כשרות"]) ∧
    ((fit a x ↔ fit b y) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases x <;> cases y <;> decide

end Talmud.BetrothalMarriageDistinction
