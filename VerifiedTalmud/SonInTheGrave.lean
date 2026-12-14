import VerifiedTalmud.Catalog
/-! 159b:8–9. Let the two equal shares make up the estate. The same term appears for both, so the son’s rule follows the husband’s. Rav Aḥa bar Minyomi, who cites the Mishna to Abaye, has no catalog entry. -/
namespace Talmud.SonInTheGrave
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "אחא", "בר", "מניומי", "לאביי", "אף", "אנן", "נמי", "תנינא", "נפל", "הבית", "עליו", "ועל", "אמו", "אלו", "ואלו", "מודים", "שיחלוקו", "ואם", "איתא", "נהי", "נמי", "דבן", "מת", "ברישא", "לירתיה", "לאמיה", "בקבריה", "ולירתו", "אינהו", "לאחי", "מאבוה", "אלא", "לאו", "שמע", "מינה", "אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב", "שמע", "מינה"]
def paragraph9 : List String := ["וטעמא", "מאי", "אמר", "אביי", "נאמרה", "סיבה", "בבן", "ונאמרה", "סיבה", "בבעל", "מה", "סיבה", "האמורה", "בבעל", "אין", "הבעל", "יורש", "את", "אשתו", "בקבר", "אף", "סיבה", "האמורה", "בבן", "אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]

def words : List String := paragraph8 ++ paragraph9
abbrev sonInheritsInGrave (husbandInheritsInGrave : Bool) := husbandInheritsInGrave

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["לאביי"]) else
  false

theorem textualCase (h e : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["אלו", "ואלו", "מודים", "שיחלוקו"]) ∧
    (2 * h = e → h + h = e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 60).take 10 = ["מה", "סיבה", "האמורה", "בבעל", "אין", "הבעל", "יורש", "את", "אשתו", "בקבר"]) ∧
    (sonInheritsInGrave h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SonInTheGrave
