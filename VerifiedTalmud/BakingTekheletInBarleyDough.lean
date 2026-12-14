import VerifiedTalmud.Catalog
/-! 43a:2–3. The flags mark the color deepening and the color fading after baking in hard barley dough. It is fit only if the color improves and does not fade. Rav Adda is not linked: the name has several bearers. “No test” refers to the tasting test; the baking test still decides, so a faded thread fails whatever else holds. -/
namespace Talmud.BakingTekheletInBarleyDough
open Catalog

def paragraph2 : List String := ["ורב", "אדא", "קמיה", "דרבא", "משמיה", "דרב", "עוירא", "אמר", "מייתי", "חמירא", "ארכסא", "דשערי", "ואפיא", "לה", "בגוויה", "אישתנאי", "למעליותא", "כשרה", "לגריעותא", "פסולה", "וסימניך", "שינוי", "שקר", "שינוי", "אמת"]
def paragraph3 : List String := ["מאי", "אין", "לה", "בדיקה", "נמי", "דקאמר", "אטעימה"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitTekhelet (deepened faded : Bool) : Bool := deepened && !faded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אדא", "קמיה", "דרבא"]) else
  if p = «rav-avira» then decide ((words.drop 4).take 3 = ["משמיה", "דרב", "עוירא"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 15).take 5 = ["אישתנאי", "למעליותא", "כשרה", "לגריעותא", "פסולה"]) ∧
    (fitTekhelet d f = true ↔ d = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 25).take 7 = ["מאי", "אין", "לה", "בדיקה", "נמי", "דקאמר", "אטעימה"]) ∧
    (fitTekhelet d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BakingTekheletInBarleyDough
