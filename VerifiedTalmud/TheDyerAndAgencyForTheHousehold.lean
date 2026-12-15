import VerifiedTalmud.Catalog
/-! 102b:8–9. Each flag identifies one of the specified household categories in either proceeding. Test only the commissioned case under the proposed answer. -/
namespace Talmud.TheDyerAndAgencyForTheHousehold
open Catalog

def paragraph8 : List String := ["תדע", "דתנן", "אחד", "המקדיש", "נכסיו", "ואחד", "המעריך", "את", "עצמו", "אין", "לו", "בכסות", "אשתו", "ולא", "בכסות", "בניו", "ולא", "בצבע", "שצבע", "לשמן", "ולא", "בסנדלים", "חדשים", "שלקחן", "לשמן"]
def paragraph9 : List String := ["ואמאי", "לימא", "הכא", "נמי", "מי", "הודיעו", "לצבע", "שיקנה", "צבעו", "לאשה", "אלא", "לאו", "משום", "דאמרינן", "[דשליחותיה", "קא", "עביד", "וכיד", "אשתו", "דמי", "הכא", "נמי]", "שליחותיה", "קא", "עביד", "וכיד", "בעה\"ב", "דמי"]

def words : List String := paragraph8 ++ paragraph9
abbrev protected54 (clothing dye sandals : Bool) := clothing || dye || sandals
abbrev byAgency (commission _notice : Bool) := if commission then some true else none

theorem textualCase (c : Bool) :
    ((words.drop 9).take 7 = ["אין", "לו", "בכסות", "אשתו", "ולא", "בכסות", "בניו"] ∧
     (words.drop 16).take 9 = ["ולא", "בצבע", "שצבע", "לשמן", "ולא", "בסנדלים", "חדשים", "שלקחן", "לשמן"]) ∧
    (protected54 c true false = true ∧ protected54 c false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 29).take 6 = ["מי", "הודיעו", "לצבע", "שיקנה", "צבעו", "לאשה"] ∧
     (words.drop 47).take 6 = ["שליחותיה", "קא", "עביד", "וכיד", "בעה\"ב", "דמי"]) ∧
    (byAgency true false = byAgency true true ∧ byAgency true false = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDyerAndAgencyForTheHousehold
