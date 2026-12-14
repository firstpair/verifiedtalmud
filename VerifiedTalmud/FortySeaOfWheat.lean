import VerifiedTalmud.Catalog
/-! 51a:1–2. He had stipulated that he could take any measure he wished, and took a large basket. The flags mark her father’s dancing and her mother’s singing. -/
namespace Talmud.FortySeaOfWheat
open Catalog

def paragraph1 : List String := ["דכל", "גריוא", "דבעינא", "שקילנא", "שקל", "דיקולא", "רבה", "חפייה", "כופרא", "וסחפיה", "על", "רישיה", "ואזל", "ואמר", "ליה", "ליכיל", "לי", "מר", "ארבעין", "גריוי", "חיטי", "דרשינא", "בך", "אחוך", "רבי", "א\"ל", "לאו", "אזהרתך", "דלא", "תבדחן", "א\"ל", "חיטי", "דרשינא", "קא", "נסיבנא"]
def paragraph2 : List String := ["א\"ל", "בר", "קפרא", "לברתיה", "דרבי", "למחר", "שתינא", "חמרא", "בריקודא", "דאבוך", "ובקירקני", "דאמך", "בן", "אלעשה", "חתניה", "דרבי", "הוה", "ועשיר", "גדול", "הוה", "אזמניה", "לבי", "הילולא", "דרבי", "שמעון", "ברבי"]

def words : List String := paragraph1 ++ paragraph2
abbrev spectacle (fatherDances motherSings : Bool) := fatherDances && motherSings

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 23).take 2 = ["אחוך", "רבי"]) else
  if p = «bar-kappara» then decide ((words.drop 36).take 3 = ["בר", "קפרא", "לברתיה"]) else
  if p = «ben-elasa» then decide ((words.drop 47).take 3 = ["בן", "אלעשה", "חתניה"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 59).take 2 = ["שמעון", "ברבי"]) else
  false

theorem textualCase (standard basket : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «ben-elasa» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 15).take 6 = ["ליכיל", "לי", "מר", "ארבעין", "גריוי", "חיטי"]) ∧
    (standard < basket → 40 * standard < 40 * basket) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «ben-elasa» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 41).take 6 = ["שתינא", "חמרא", "בריקודא", "דאבוך", "ובקירקני", "דאמך"]) ∧
    (spectacle f m = true ↔ (f = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.FortySeaOfWheat
