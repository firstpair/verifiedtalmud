import VerifiedTalmud.Catalog
/-! 72b:15–17. The flags mark Rabbi Yehuda’s view and a minor. All are fit except a deaf-mute, an imbecile and a minor; Rabbi Yehuda admits the minor (and disqualifies a woman and a hermaphrodite). The flags mark fitness to gather the ashes and reading the plural as an extension. For the Rabbis, those unfit to gather are unfit to sanctify; for Rabbi Yehuda the plural makes even those unfit there fit here. -/
namespace Talmud.MinorFitToSanctifyPurificationWater
open Catalog

def paragraph15 : List String := ["ואזדו", "לטעמייהו", "דתניא", "הכל", "כשרים", "לקדש", "חוץ", "מחרש", "שוטה", "וקטן", "רבי", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה", "ובאנדרוגינוס"]
def paragraph16 : List String := ["מאי", "טעמא", "דרבנן", "דכתיב", "(במדבר", "יט,", "יז)", "ולקחו", "לטמא", "מעפר", "שריפת", "החטאת", "הנך", "דפסלי", "באסיפה", "פסולין", "בקידוש", "הנך", "דכשרין", "באסיפה", "כשרים", "בקידוש"]
def paragraph17 : List String := ["ורבי", "יהודה", "אמר", "לך", "א\"כ", "נימא", "קרא", "ולקח", "מאי", "ולקחו", "דאפי'", "הנך", "דפסולין", "התם", "כשרים", "הכא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev minorFit (yehudaView minor : Bool) := !minor || yehudaView
abbrev fitToSanctify (fitForGathering pluralReading : Bool) := fitForGathering || pluralReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["רבי", "יהודה", "מכשיר", "בקטן"]) ∧
    (minorFit true m = true ∧ minorFit false true = false ∧ minorFit v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 8 = ["מאי", "ולקחו", "דאפי'", "הנך", "דפסולין", "התם", "כשרים", "הכא"]) ∧
    (fitToSanctify false true = true ∧ fitToSanctify false false = false ∧ fitToSanctify true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MinorFitToSanctifyPurificationWater
