import VerifiedTalmud.Catalog
/-! 71a:17–18. The flags mark presence at preparation and at eating. Slaves bought between preparation and eating fit the case. The first flag marks an uncircumcised son, the second that his circumcision is already due. A son born between preparation and eating is uncircumcised before his eighth day, and the Gemara concludes that this too counts. -/
namespace Talmud.PresentAtEatingAbsentAtPreparation
open Catalog

def paragraph17 : List String := ["בשלמא", "עבדיו", "משכחת", "לה", "דאיתנהו", "בשעת", "אכילה", "וליתנהו", "בשעת", "עשיה", "כגון", "דזבנינהו", "ביני", "ביני"]
def paragraph18 : List String := ["אלא", "זכריו", "דאיתנהו", "בשעת", "אכילה", "וליתנהו", "בשעת", "עשיה", "היכי", "משכחת", "לה", "לאו", "דאתילוד", "בין", "עשיה", "לאכילה", "ש\"מ", "ערלות", "שלא", "בזמנה", "הויא", "ערלות"]

def words : List String := paragraph17 ++ paragraph18
abbrev presentOnlyAtEating (atPreparation atEating : Bool) := atEating && !atPreparation
abbrev barsFromPaschalLamb (uncircumcised _inItsTime : Bool) := uncircumcised

theorem textualCase (e p : Bool) :
    ((words.drop 10).take 4 = ["כגון", "דזבנינהו", "ביני", "ביני"]) ∧
    (presentOnlyAtEating false true = true ∧ presentOnlyAtEating true e = false ∧ presentOnlyAtEating p false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (t : Bool) :
    ((words.drop 31).take 5 = ["ערלות", "שלא", "בזמנה", "הויא", "ערלות"]) ∧
    (barsFromPaschalLamb true false = true ∧ barsFromPaschalLamb true true = true ∧ barsFromPaschalLamb false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PresentAtEatingAbsentAtPreparation
