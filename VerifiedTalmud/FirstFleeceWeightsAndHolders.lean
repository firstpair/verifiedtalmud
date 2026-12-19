import VerifiedTalmud.Catalog
/-! 135a:5–10. Measure clean wool in Galilean units at two per Judean sela. Keep the exemption for dyeing distinct from washing, and assume the other conditions of the gift. For an otherwise qualifying sale the seller keeps part and the lots are distinguished by kind or sex. In the separate dedication question the initial reply distinguishes the treasury from the altar, so an altar-only ban would leave a gap. -/
namespace Talmud.FirstFleeceWeightsAndHolders
open Catalog

def paragraph5 : List String := ["וכמה", "נותנין", "לו", "משקל", "חמש", "סלעים", "ביהודה", "שהן", "עשר", "סלעים", "בגליל", "מלובן", "ולא", "צואי", "כדי", "לעשות", "ממנו", "בגד", "קטן", "שנאמר", "(דברים", "יח,", "ד)", "תתן", "לו", "שיהא", "בו", "כדי", "מתנה"]
def paragraph6 : List String := ["לא", "הספיק", "ליתנו", "לו", "עד", "שצבעו", "פטור", "לבנו", "ולא", "צבעו", "חייב"]
def paragraph7 : List String := ["הלוקח", "גז", "צאנו", "של", "עובד", "כוכבים", "פטור", "מראשית", "הגז", "הלוקח", "גז", "צאנו", "של", "חבירו", "אם", "שייר", "המוכר", "חייב", "לא", "שייר", "הלוקח", "חייב", "היו", "לו", "שני", "מינים", "שחופות", "ולבנות", "מכר", "לו", "שחופות", "אבל", "לא", "לבנות", "זכרים", "אבל", "לא", "נקבות", "זה", "נותן", "לעצמו", "וזה", "נותן", "לעצמו:"]
def paragraph8 : List String := ["גמ׳", "במוקדשין", "מאי", "טעמא", "לא", "אמר", "קרא", "(דברים", "יח,", "ד)", "צאנך", "ולא", "צאן", "הקדש"]
def paragraph9 : List String := ["טעמא", "דכתב", "רחמנא", "צאנך", "הא", "לאו", "הכי", "הוה", "אמינא", "קדשים", "חייבים", "בראשית", "הגז", "הא", "לאו", "בני", "גיזה", "נינהו", "דכתיב", "(דברים", "טו,", "יט)", "ולא", "תגוז", "בכור", "צאנך"]
def paragraph10 : List String := ["אי", "בקדשי", "מזבח", "הכי", "נמי", "הכא", "במאי", "עסקינן", "בקדשי", "בדק", "הבית"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
inductive Stock where
  | ordinary | foreign | altar | treasury
  deriving DecidableEq
def eligible (flock : Stock) (dyed : Bool) := flock == .ordinary && !dyed
def shares (kept separateKind : Bool) := (kept, !kept || separateKind)
def shearingBanAlone (flock : Stock) := flock == .altar

theorem textualCase (n : Nat) (dyed : Bool) :
    ((words.drop 3).take 11 = ["משקל", "חמש", "סלעים", "ביהודה", "שהן", "עשר", "סלעים", "בגליל", "מלובן", "ולא", "צואי"] ∧
     (words.drop 33).take 7 = ["עד", "שצבעו", "פטור", "לבנו", "ולא", "צבעו", "חייב"] ∧
     (words.drop 41).take 6 = ["גז", "צאנו", "של", "עובד", "כוכבים", "פטור"]) ∧
    ((5 ≤ n ↔ 10 ≤ n*2) ∧ (eligible .ordinary dyed = true ↔ dyed = false) ∧ eligible .foreign dyed = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · omega
  · cases dyed <;> decide

theorem consequence (kept distinctKind : Bool) :
    ((words.drop 54).take 8 = ["אם", "שייר", "המוכר", "חייב", "לא", "שייר", "הלוקח", "חייב"] ∧
     (words.drop 78).take 6 = ["זה", "נותן", "לעצמו", "וזה", "נותן", "לעצמו:"] ∧
     (words.drop 94).take 4 = ["צאנך", "ולא", "צאן", "הקדש"] ∧
     (words.drop 120).take 4 = ["ולא", "תגוז", "בכור", "צאנך"] ∧
     (words.drop 132).take 3 = ["בקדשי", "בדק", "הבית"]) ∧
    ((shares kept distinctKind = (true,true) ↔ kept = true ∧ distinctKind = true) ∧ shearingBanAlone .treasury = false ∧ eligible .treasury false = false) := by
  refine ⟨by decide, ?_⟩
  cases kept <;> cases distinctKind <;> decide

end Talmud.FirstFleeceWeightsAndHolders
