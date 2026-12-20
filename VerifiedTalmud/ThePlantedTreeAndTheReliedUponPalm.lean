import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:7, 15a:18. Combine the height test in handbreadths with the answer stipulating deliberate planting. A model accepting this case can exclude every unintended planting. With no reliance the two tests both fail. The inference about prior reliance favors one. The continuing disagreement of Abaye and Rava over the balcony in the house of Bar Ḥavu prevents treating it as a consensus. -/
namespace Talmud.ThePlantedTreeAndTheReliedUponPalm
open Catalog

def paragraph7 : List String := ["ת\"ש", "אילן", "המסיך", "על", "הארץ", "אם", "אין", "נופו", "גבוה", "מן", "הארץ", "ג'", "טפחים", "מטלטלין", "תחתיו", "הכא", "נמי", "במאי", "עסקינן", "שנטעו", "מתחילה", "לכך"]
def paragraph18 : List String := ["טעמא", "דלא", "סמכינן", "הא", "סמכינן", "הוי", "לחי"]
def context15ap17 : List String := ["תא", "שמע", "דרב", "הוה", "יתיב", "בההוא", "מבואה", "הוה", "יתיב", "רב", "הונא", "קמיה", "אמר", "ליה", "לשמעיה", "זיל", "אייתי", "לי", "כוזא", "דמיא", "עד", "דאתא", "נפל", "לחיא", "אחוי", "ליה", "בידיה", "קם", "אדוכתיה", "אמר", "ליה", "רב", "הונא", "לא", "סבר", "לה", "מר", "לסמוך", "אדיקלא", "אמר", "דמי", "האי", "מרבנן", "כמאן", "דלא", "פרשי", "אינשי", "שמעתא", "מי", "סמכינן", "עליה", "מאתמול"]
def context15ap19 : List String := ["לימא", "אביי", "ורבא", "בדלא", "סמכינן", "עליה", "פליגי", "הא", "סמכינן", "עליה", "הוה", "לחי", "לא", "ס\"ד", "דההוא", "ברקא", "דהוה", "בי", "בר", "חבו", "דהוו", "פליגי", "בה", "אביי", "ורבא", "כולי", "שנייהו:"]
def words : List String := paragraph7 ++ paragraph18

def canopy (clearance : Nat) (planned : Bool) := clearance < 3 ∧ planned = true
def post (planned relied acceptIncidental : Bool) := relied && (planned || acceptIncidental)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context15ap17.drop 2).take 3 = ["דרב", "הוה", "יתיב"]) else
  if p = «rav-huna» then decide ((context15ap17.drop 9).take 3 = ["רב", "הונא", "קמיה"]) else
  if p = «house-of-bar-havu» then decide ((context15ap19.drop 17).take 3 = ["בי", "בר", "חבו"]) else
  if p = «abaye» then decide ((context15ap19.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context15ap19.drop 2).take 1 = ["ורבא"]) else
  false

theorem canopyRule (h : Nat) :
    ((words.drop 5).take 8 = ["אם", "אין", "נופו", "גבוה", "מן", "הארץ", "ג'", "טפחים"] ∧
     (words.drop 19).take 3 = ["שנטעו", "מתחילה", "לכך"]) ∧
    ((canopy h true ↔ h ≤ 2) ∧ ¬canopy h false) := by
  refine ⟨by decide, ?_⟩
  simp [canopy] <;> omega

theorem priorReliance (made relied : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «house-of-bar-havu» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["טעמא", "דלא", "סמכינן", "הא", "סמכינן", "הוי", "לחי"]) ∧
    (post made relied true ≠ post made relied false ↔ made = false ∧ relied = true) := by
  refine ⟨by decide, ?_⟩
  cases made <;> cases relied <;> decide

end Talmud.ThePlantedTreeAndTheReliedUponPalm
