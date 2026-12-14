import VerifiedTalmud.Catalog
/-! 90a:9–10. The flags mark blood that became impure and its deliberate sprinkling. The count is of effects: the owners’ atonement and permission to eat the meat. Deliberate sprinkling of impure blood loses only the eating; the owners are still atoned. The Torah says the priests eat and the owners are atoned; the answer is that a rabbinic decree may uproot a Torah mitzva by passive refraining. The flags mark a rabbinic decree and a passive instruction. -/
namespace Talmud.OwnersAtonedButMeatNotEaten
open Catalog

def paragraph9 : List String := ["אמר", "רבי", "יוסי", "בר", "חנינא", "מאי", "לא", "הורצה", "דקאמר", "להתיר", "בשר", "באכילה", "אבל", "בעלים", "נתכפרו", "בו"]
def paragraph10 : List String := ["סוף", "סוף", "קמתעקרא", "אכילת", "בשר", "וכתיב", "(שמות", "כט,", "לג)", "ואכלו", "אתם", "אשר", "כפר", "בהם", "מלמד", "שהכהנים", "אוכלים", "ובעלים", "מתכפרים", "א\"ל", "שב", "ואל", "תעשה", "שאני"]

def words : List String := paragraph9 ++ paragraph10
abbrev effects (impure deliberate : Bool) : Nat := if impure && deliberate then 1 else 2
abbrev mayUproot (rabbinicDecree passive : Bool) := rabbinicDecree && passive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (i d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 4 = ["אבל", "בעלים", "נתכפרו", "בו"]) ∧
    (effects i d ≥ 1 ∧ (effects i d = 1 ↔ i = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 36).take 4 = ["שב", "ואל", "תעשה", "שאני"]) ∧
    (mayUproot r p = true ↔ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.OwnersAtonedButMeatNotEaten
