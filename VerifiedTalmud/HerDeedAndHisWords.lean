import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45b:3–4. The first flag is the premise objected to, that status is fixed by the time of the sin. The speakers of this exchange are not identified here. 1 stands for a young woman and 2 for a grown woman. Her deed was done at the first stage; his words bring liability only later. Some attribute the answer to Rabbi Yitzḥak bar Abba. -/
namespace Talmud.HerDeedAndHisWords
open Catalog

def paragraph3 : List String := ["א\"ל", "רבי", "חנניא", "לרבי", "אילעא", "אי", "הכי", "מילקא", "נמי", "לילקי", "ומאה", "סלע", "נמי", "לישלם", "א\"ל", "רחמנא", "ניצלן", "מהאי", "דעתא", "אדרבה", "רחמנא", "ניצלן", "מדעתא", "דידך"]
def paragraph4 : List String := ["וטעמא", "מאי", "אמר", "רבי", "יצחק", "בר", "אבין", "ואיתימא", "רבי", "יצחק", "בר", "אבא", "זו", "מעשיה", "גרמו", "לה", "וזה", "עקימת", "שפתיו", "גרמו", "לו", "זו", "מעשיה", "גרמו", "לה", "כשהיא", "זנאי", "נערה", "זנאי", "וזה", "עקימת", "שפתיו", "גרמו", "לו", "אימת", "קא", "מיחייב", "ההיא", "שעתא", "וההיא", "שעתא", "בוגרת", "הואי"]

def words : List String := paragraph3 ++ paragraph4
abbrev alsoPunished (statusFixedAtSin defamed : Bool) := statusFixedAtSin && defamed
abbrev judgedAs (causeIsDeed : Bool) (atDeed atTrial : Nat) : Nat := if causeIsDeed then atDeed else atTrial

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-avin» then decide ((words.drop 28).take 3 = ["יצחק", "בר", "אבין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 7).take 7 = ["מילקא", "נמי", "לילקי", "ומאה", "סלע", "נמי", "לישלם"]) ∧
    (alsoPunished s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 36).take 9 = ["זו", "מעשיה", "גרמו", "לה", "וזה", "עקימת", "שפתיו", "גרמו", "לו"]) ∧
    (judgedAs true 1 2 = 1 ∧ judgedAs false 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerDeedAndHisWords
