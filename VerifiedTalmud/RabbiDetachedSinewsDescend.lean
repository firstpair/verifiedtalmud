import VerifiedTalmud.Catalog
/-! 90a:16–17. The first flag marks sinews and bones still attached, the second Rabbi’s view. Rabbi reconciles the two verses: attached ones ascend, detached ones descend even from the top of the altar. For the Rabbis attached parts need no verse, so the verse includes detached ones: on their view the parts ascend either way. -/
namespace Talmud.RabbiDetachedSinewsDescend
open Catalog

def paragraph16 : List String := ["רבי", "אומר", "כתוב", "אחד", "אומר", "והקטיר", "הכהן", "את", "הכל", "ריבה", "וכתוב", "אחד", "אומר", "ועשית", "עולותיך", "הבשר", "והדם", "מיעט", "הא", "כיצד", "מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"]
def paragraph17 : List String := ["ורבנן", "מחוברין", "לא", "איצטריך", "קרא", "לרבויי", "מידי", "דהוה", "אראשה", "של", "עולה", "כי", "איצטריך", "קרא", "לפרשו"]

def words : List String := paragraph16 ++ paragraph17
abbrev ascends (attached rabbiView : Bool) : Bool := attached || !rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 8 = ["מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"]) ∧
    (ascends true true = true ∧ ascends false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 28).take 6 = ["ורבנן", "מחוברין", "לא", "איצטריך", "קרא", "לרבויי"]) ∧
    (ascends a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiDetachedSinewsDescend
