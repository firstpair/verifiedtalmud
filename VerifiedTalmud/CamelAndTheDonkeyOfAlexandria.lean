import VerifiedTalmud.Catalog
/-! 67b:17–18. The flags mark blood and excretion left behind. With neither, the act was a deception of the eyes. The flags mark that the buyer examined the animal with water and that he is a distinguished man. One who did not examine bears the loss, unless, like Ze’iri, he is distinguished. -/
namespace Talmud.CamelAndTheDonkeyOfAlexandria
open Catalog

def paragraph17 : List String := ["א\"ל", "רב", "לרבי", "חייא", "לדידי", "חזי", "לי", "ההוא", "טייעא", "דשקליה", "לספסירא", "וגיידיה", "לגמלא", "וטרף", "ליה", "בטבלא", "וקם", "אמר", "ליה", "לבתר", "הכי", "דם", "ופרתא", "מי", "הואי", "אלא", "ההיא", "אחיזת", "עינים", "הוה"]
def paragraph18 : List String := ["זעירי", "איקלע", "לאלכסנדריא", "של", "מצרים", "זבן", "חמרא", "כי", "מטא", "לאשקוייה", "מיא", "פשר", "וקם", "גמלא", "דוסקניתא", "אמרו", "ליה", "אי", "לאו", "זעירי", "את", "לא", "הוה", "מהדרינן", "לך", "מי", "איכא", "דזבין", "מידי", "הכא", "ולא", "בדיק", "ליה", "אמיא:"]

def words : List String := paragraph17 ++ paragraph18
abbrev realAct (blood excretion : Bool) : Bool := blood || excretion
abbrev refunded (examinedWithWater distinguished : Bool) : Bool := examinedWithWater || distinguished

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["א\"ל", "רב", "לרבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 4 = ["רב", "לרבי", "חייא", "לדידי"]) else
  if p = «zeiri» then decide ((words.drop 30).take 3 = ["זעירי", "איקלע", "לאלכסנדריא"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 21).take 4 = ["דם", "ופרתא", "מי", "הואי"]) ∧
    (realAct false false = false ∧ realAct true e = true ∧ realAct b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 47).take 8 = ["אי", "לאו", "זעירי", "את", "לא", "הוה", "מהדרינן", "לך"]) ∧
    (refunded false true = true ∧ refunded false false = false ∧ refunded true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CamelAndTheDonkeyOfAlexandria
