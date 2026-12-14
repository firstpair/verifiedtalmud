import VerifiedTalmud.Catalog
/-! 40a:2–3. The flag records visiting. One who does not visit prays neither way. Number the days of the illness from one. On the first day he asked that it not be revealed. -/
namespace Talmud.VisitingTheSickPrayer
open Catalog

def paragraph2 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "כל", "המבקר", "את", "החולה", "גורם", "לו", "שיחיה", "וכל", "שאינו", "מבקר", "את", "החולה", "גורם", "לו", "שימות", "מאי", "גרמא", "אילימא", "כל", "המבקר", "את", "החולה", "מבקש", "עליו", "רחמים", "שיחיה", "וכל", "שאין", "מבקר", "את", "החולה", "מבקש", "עליו", "רחמים", "שימות", "שימות", "ס\"ד", "אלא", "כל", "שאין", "מבקר", "חולה", "אין", "מבקש", "עליו", "רחמים", "לא", "שיחיה", "ולא", "שימות"]
def paragraph3 : List String := ["רבא", "יומא", "קדמאה", "דחליש", "אמר", "להון", "לא", "תיגלו", "לאיניש", "דלא", "לתרע", "מזליה", "מכאן", "ואילך", "אמר", "להון", "פוקו", "ואכריזו", "בשוקא", "דכל", "דסני", "לי", "ליחדי", "לי", "וכתיב", "(משלי", "כד,", "יז)", "בנפול", "אויבך", "אל", "תשמח", "וגו'", "ודרחים", "לי", "ליבעי", "עלי", "רחמי"]

def words : List String := paragraph2 ++ paragraph3
abbrev prays (visits : Bool) := visits
abbrev announce (day : Nat) : Bool := decide (1 < day)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «rava» then decide ((words.drop 55).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 12 = ["כל", "שאין", "מבקר", "חולה", "אין", "מבקש", "עליו", "רחמים", "לא", "שיחיה", "ולא", "שימות"]) ∧
    (prays v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 3 = ["יומא", "קדמאה", "דחליש"] ∧
     (words.drop 67).take 2 = ["מכאן", "ואילך"]) ∧
    (announce 1 = false ∧ announce 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VisitingTheSickPrayer
