import VerifiedTalmud.Catalog
/-! 21a:8–9. The number is the day of Nisan to which the season of Tevet extends. The second flag marks a moon that is visible through the day. -/
namespace Talmud.SeasonOfTevetAndTheFullMoon
open Catalog

def paragraph8 : List String := ["שלח", "ליה", "רב", "הונא", "בר", "אבין", "לרבא", "כד", "חזית", "דמשכה", "תקופת", "טבת", "עד", "שיתסר", "בניסן", "עברה", "לההיא", "שתא", "ולא", "תחוש", "לה", "דכתיב", "(דברים", "טז,", "א)", "שמור", "את", "חדש", "האביב", "שמור", "אביב", "של", "תקופה", "שיהא", "בחדש", "ניסן"]
def paragraph9 : List String := ["אמר", "להו", "רב", "נחמן", "להנהו", "נחותי", "ימא", "אתון", "דלא", "ידעיתו", "בקביעא", "דירחא", "כי", "חזיתו", "סיהרא", "דמשלים", "ליומא", "בעירו", "חמירא"]

def words : List String := paragraph8 ++ paragraph9
abbrev intercalate (lastDayOfTevetSeason : Nat) : Bool := decide (16 ≤ lastDayOfTevetSeason)
abbrev burnLeaven (knowCalendar moonFillsDay : Bool) := knowCalendar || moonFillsDay

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-avin» then decide ((words.drop 2).take 4 = ["רב", "הונא", "בר", "אבין"]) else
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 38).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 11 = ["כד", "חזית", "דמשכה", "תקופת", "טבת", "עד", "שיתסר", "בניסן", "עברה", "לההיא", "שתא"]) ∧
    (intercalate 16 = true ∧ intercalate 15 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna-b-avin» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 48).take 7 = ["כי", "חזיתו", "סיהרא", "דמשלים", "ליומא", "בעירו", "חמירא"]) ∧
    (burnLeaven false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeasonOfTevetAndTheFullMoon
