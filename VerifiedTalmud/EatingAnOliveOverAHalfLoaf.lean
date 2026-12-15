import VerifiedTalmud.Catalog
/-! 31b:2–4. First flag: the intended eating spans more than the time of eating a half-loaf; second: sacrificial eating is compared to the altar’s consumption rather than to ordinary eating. If the altar comparison holds, the intent still renders piggul. First flag: the first half-olive intent is to eat; second: the second is also to eat. Intents to eat and to burn do not combine; two intents to eat do. -/
namespace Talmud.EatingAnOliveOverAHalfLoaf
open Catalog

def paragraph2 : List String := ["בעי", "רבא", "חישב", "לאכול", "כזית", "ביתר", "מכדי", "אכילת", "פרס", "מהו", "לאכילת", "גבוה", "מדמינן", "ליה", "או", "לאכילת", "הדיוט", "מדמינן", "ליה"]
def paragraph3 : List String := ["אמר", "אביי", "ת\"ש", "לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין", "טעמא", "דלאכול", "ולהקטיר", "הא", "לאכול", "ולאכול", "מצטרף", "והא", "הקטרה", "ביותר", "מכדי", "אכילת", "פרס", "הוא"]
def paragraph4 : List String := ["דלמא", "בהיסק", "גדול:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev piggulIf (overPras likeAltar : Bool) : Bool := !overPras || likeAltar
abbrev joins (firstEat secondEat : Bool) : Bool := firstEat == secondEat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["חישב", "לאכול", "כזית", "ביתר", "מכדי", "אכילת", "פרס"]) ∧
    (piggulIf false a = true ∧ piggulIf true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 4 = ["שאין", "אכילה", "והקטרה", "מצטרפין"]) ∧
    (joins true z = z ∧ joins false true = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.EatingAnOliveOverAHalfLoaf
