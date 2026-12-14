import VerifiedTalmud.Catalog
/-! 67b:16–18. Food 0 is lean red meat on coals with diluted wine, food 1 fatty meat on coals with undiluted wine; the flag says the Exilarch’s household reverses whatever he asks. Knowing they reverse his requests, he asked for 0 and received 1, which he needed after the snow; Yalta then warmed him in the bathhouse. The first flag says the man is cold, the second that he is working. Rav Yosef turned a millstone and Rav Sheshet carried beams, saying that labour warms the one who does it. -/
namespace Talmud.AmramThePiousAndWarmingLabour
open Catalog

def paragraph16 : List String := ["רב", "עמרם", "חסידא", "כי", "הוה", "מצערין", "ליה", "בי", "ריש", "גלותא", "הוו", "מגנו", "ליה", "אתלגא", "למחר", "אמרו", "ליה", "מאי", "ניחא", "ליה", "למר", "דלייתו", "ליה", "אמר", "הני", "כל", "דאמינא", "להו", "מיפך", "אפכי", "אמר", "להו", "בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא", "אייתו", "ליה", "אינהו", "בישרא", "שמינא", "אגומרי", "וחמרא", "חייא"]
def paragraph17 : List String := ["שמעה", "ילתא", "ומעיילה", "ליה", "לבי", "מסותא", "ומוקמי", "ליה", "במיא", "דבי", "מסותא", "עד", "דמהפכי", "מיא", "דבי", "מסותא", "והוו", "דמא", "וקאי", "בישריה", "פשיטי", "פשיטי"]
def paragraph18 : List String := ["רב", "יוסף", "איעסק", "בריחיא", "רב", "ששת", "איעסק", "בכשורי", "אמר", "גדולה", "מלאכה", "שמחממת", "את", "בעליה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev served (asked : Nat) (hostsReverse : Bool) : Nat := if hostsReverse then 1 - asked else asked
abbrev warm (cold working : Bool) : Bool := !cold || working

def inPassage (p : Person) : Bool :=
  if p = «rav-amram-the-pious» then decide ((words.drop 0).take 3 = ["רב", "עמרם", "חסידא"]) else
  if p = «yalta» then decide ((words.drop 45).take 2 = ["שמעה", "ילתא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 67).take 3 = ["רב", "יוסף", "איעסק"]) else
  if p = «rav-sheshet» then decide ((words.drop 71).take 3 = ["רב", "ששת", "איעסק"]) else
  false

theorem textualCase  :
    (inPassage «rav-amram-the-pious» = true ∧
     inPassage «yalta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 24).take 6 = ["הני", "כל", "דאמינא", "להו", "מיפך", "אפכי"]) ∧
    (served 0 true = 1 ∧ served 1 true = 0 ∧ served 0 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-amram-the-pious» = true ∧
     inPassage «yalta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 76).take 5 = ["גדולה", "מלאכה", "שמחממת", "את", "בעליה"]) ∧
    (warm true true = true ∧ warm true false = false ∧ warm false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AmramThePiousAndWarmingLabour
