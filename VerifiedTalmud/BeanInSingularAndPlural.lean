import VerifiedTalmud.Catalog
/-! 53b:8. Apply the teaching following Shimon ben Gamliel’s wheat example. It accords with Rabbi Yehuda’s permission to chew the raw bean when only the singular is used. The plural controls this use. Compare the coverage of cooked and raw beans. Test every combination, including the empty combination as a baseline. -/
namespace Talmud.BeanInSingularAndPlural
open Catalog

def words : List String := ["גריס", "שאני", "טועם", "אסור", "לבשל", "ומותר", "לכוס", "גריסין", "שאני", "טועם", "אסור", "לכוס", "ומותר", "לבשל", "גריס", "גריסין", "שאני", "טועם", "אסור", "בין", "לבשל", "בין", "לכוס:"]
def context53bp6 : List String := ["חטה", "חטין", "שאני", "טועם", "אסור", "בהן", "בין", "קמח", "בין", "הפת", "גריס", "גריסין", "שאני", "טועם", "אסור", "בהן", "בין", "חיין", "בין", "מבושלין", "רבי", "יהודה", "אומר", "קונם", "גריס", "או", "חטה", "שאני", "טועם", "מותר", "לכוס", "חיים:"]
def context53bp7 : List String := ["גמ׳", "תניא", "ר'", "שמעון", "בן", "גמליאל", "אומר", "חטה", "שאני", "טועם", "אסור", "לאפות", "ומותר", "לכוס", "חטים", "שאני", "טועם", "אסור", "לכוס", "ומותר", "לאפות", "חטה", "חטין", "שאני", "טועם", "אסור", "בין", "לכוס", "בין", "לאפות"]


def excludes (singular plural cooked : Bool) := if cooked then singular else plural

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context53bp6.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context53bp7.drop 3).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem uncooked (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context53bp7.drop 7).take 7 = ["חטה", "שאני", "טועם", "אסור", "לאפות", "ומותר", "לכוס"] ∧
     (words.drop 0).take 7 = ["גריס", "שאני", "טועם", "אסור", "לבשל", "ומותר", "לכוס"]) ∧
    (excludes true p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem union (s p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 7 = ["גריסין", "שאני", "טועם", "אסור", "לכוס", "ומותר", "לבשל"] ∧
     (words.drop 18).take 5 = ["אסור", "בין", "לבשל", "בין", "לכוס:"]) ∧
    ((excludes s p true = true ∧ excludes s p false = true) ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.BeanInSingularAndPlural
