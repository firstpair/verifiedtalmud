import VerifiedTalmud.Catalog
/-! 7a:15. Model switching the intended beneficiary of a sin offering. The proposed exclusion requires both another person and a need for comparable atonement. For the first case set comparable need to true and for the second to false. Holding the beneficiary fixed at the actual owner removes this ground of distinction. -/
namespace Talmud.AComparableObligation
open Catalog

def words : List String := ["מאי", "טעמא", "וכפר", "עליו", "עליו", "ולא", "על", "חבירו", "חבירו", "דומיא", "דידיה", "במחוייב", "כפרה", "כמותו"]
def context7ap14 : List String := ["ואמר", "רבא", "חטאת", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "פסולה", "על", "מי", "שמחוייב", "עולה", "כשרה"]


def displaced (other sameNeed : Bool) := other && sameNeed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context7ap14.drop 0).take 2 = ["ואמר", "רבא"]) else
  false

theorem anotherDebtor (o n : Bool) :
    (inPassage «rava» = true ∧
     (context7ap14.drop 9).take 5 = ["על", "מי", "שמחוייב", "עולה", "כשרה"] ∧
     (words.drop 4).take 4 = ["עליו", "ולא", "על", "חבירו"] ∧
     (words.drop 8).take 3 = ["חבירו", "דומיא", "דידיה"]) ∧
    (displaced o n ≠ o ↔ o = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

theorem differentOfferings (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 3 = ["במחוייב", "כפרה", "כמותו"]) ∧
    (displaced o true ≠ displaced o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AComparableObligation
