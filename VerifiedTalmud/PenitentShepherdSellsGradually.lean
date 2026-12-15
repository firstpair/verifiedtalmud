import VerifiedTalmud.Catalog
/-! 80a:8–9. The first flag marks one who keeps animals he may not raise, the second one who has repented. The baraita lets the penitent sell gradually; the obligation to sell at once is taken to apply only to one who has not repented. The first flag marks the vow, the second that he has found a house or a wife fitting for him. He is not compelled to take the first he sees, only one fitting for him. -/
namespace Talmud.PenitentShepherdSellsGradually
open Catalog

def paragraph8 : List String := ["ת\"ר", "רועה", "שעשה", "תשובה", "אין", "מחייבין", "אותו", "למכור", "מיד", "אלא", "מוכר", "על", "יד", "על", "יד", "וכן", "גר", "שנפלו", "לו", "כלבים", "וחזירים", "בירושתו", "אין", "מחייבין", "אותו", "למכור", "מיד", "אלא", "מוכר", "על", "יד", "על", "יד"]
def paragraph9 : List String := ["וכן", "מי", "שנדר", "ליקח", "בית", "וליקח", "אשה", "בארץ", "ישראל", "אין", "מחייבין", "אותו", "ליקח", "מיד", "עד", "שימצא", "את", "ההוגנת", "לו"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustSellAtOnce (keepsForbidden repented : Bool) : Bool := keepsForbidden && !repented
abbrev mustAcquire (vowed foundFitting : Bool) : Bool := vowed && foundFitting

theorem textualCase (k : Bool) :
    ((words.drop 1).take 8 = ["רועה", "שעשה", "תשובה", "אין", "מחייבין", "אותו", "למכור", "מיד"]) ∧
    (mustSellAtOnce true true = false ∧ mustSellAtOnce true false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (v : Bool) :
    ((words.drop 42).take 10 = ["אין", "מחייבין", "אותו", "ליקח", "מיד", "עד", "שימצא", "את", "ההוגנת", "לו"]) ∧
    (mustAcquire v false = false ∧ mustAcquire true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PenitentShepherdSellsGradually
