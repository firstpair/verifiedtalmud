import VerifiedTalmud.Catalog
/-! 44a:16–19. Rabbi Yehoshua ben Levi fines one who sells his slave to a gentile up to ten times its price; Reish Lakish fines one who sells a large animal up to a hundred times. The price is free. The flags mark that the father’s offense was a Torah prohibition and that he died. For slitting a firstborn’s ear (a Torah prohibition) the son is fined after him, but selling a slave is rabbinic, as Rabbi Yirmeya puts to Rabbi Assi; the question is left open. -/
namespace Talmud.FiningOneWhoSellsHisSlaveToAGentile
open Catalog

def paragraph16 : List String := ["ואיכא", "דאמרי", "אמר", "רבי", "יהושע", "בן", "לוי", "המוכר", "עבדו", "לעובד", "כוכבים", "קונסין", "אותו", "עד", "עשרה", "בדמיו", "דוקא", "או", "לאו", "דוקא", "תא", "שמע", "דאמר", "ריש", "לקיש", "המוכר", "בהמה", "גסה", "לעובד", "כוכבים", "קונסין", "אותו", "עד", "מאה", "בדמיה"]
def paragraph17 : List String := ["שאני", "עבד", "דלא", "הדר", "ליה"]
def paragraph18 : List String := ["אלא", "בהמה", "טעמא", "מאי", "משום", "דהדרא", "ליה", "לקנסיה", "טפי", "חד", "אלא", "עבד", "מילתא", "דלא", "שכיחא", "ומלתא", "דלא", "שכיחא", "לא", "גזרי", "בה", "רבנן"]
def paragraph19 : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "אסי", "מכר", "עבדו", "ומת", "מהו", "שיקנסו", "את", "בנו", "אחריו", "אם", "תימצי", "לומר", "צרם", "אוזן", "בכור", "ומת", "קנסו", "בנו", "אחריו", "משום", "דאיסורא", "דאורייתא", "היא", "אבל", "הכא", "איסורא", "דרבנן"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev fineCap (isSlave : Bool) (price : Nat) : Nat := (if isSlave then 10 else 100) * price
abbrev sonFined (torahProhibition fatherDied : Bool) : Bool := torahProhibition && fatherDied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 64).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-assi» then decide ((words.drop 66).take 2 = ["מרבי", "אסי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 3 = ["עד", "עשרה", "בדמיו"]) ∧
    (fineCap true p = 10 * p ∧ fineCap false p = 100 * p) := by
  refine ⟨by decide, ?_⟩
  simp [fineCap]

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 68).take 8 = ["מכר", "עבדו", "ומת", "מהו", "שיקנסו", "את", "בנו", "אחריו"]) ∧
    (sonFined false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FiningOneWhoSellsHisSlaveToAGentile
