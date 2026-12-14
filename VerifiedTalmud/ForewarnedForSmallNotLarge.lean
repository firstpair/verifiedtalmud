import VerifiedTalmud.Catalog
/-! 37a:10–13. The first flag records that the ox is forewarned for this victim, the second Rav Zevid’s default that an ox forewarned for some is presumed forewarned for others. Without the default only an ox forewarned for this victim pays in full. -/
namespace Talmud.ForewarnedForSmallNotLarge
open Catalog

def paragraph10 : List String := ["רב", "זביד", "דייק", "מסיפא", "דקתני", "מועד", "לקטנים", "ואינו", "מועד", "לגדולים", "אי", "אמרת", "בשלמא", "ואינו", "מועד", "קתני", "הא", "סתמיה", "הוי", "מועד", "הא", "קמ\"ל", "דאפי'", "מקטנים", "לגדולים", "נמי", "מסתמא", "הוי", "מועד"]
def paragraph11 : List String := ["אלא", "אי", "אמרת", "אינו", "מועד", "קתני", "סתמא", "לא", "הוי", "מועד"]
def paragraph12 : List String := ["השתא", "י\"ל", "מקטנים", "לקטנים", "דעלמא", "סתמא", "לא", "הוי", "מועד", "מקטנים", "לגדולים", "צריכא", "למימר", "דלא", "הוי", "מועד"]
def paragraph13 : List String := ["ורב", "פפא", "אמר", "לך", "אצטריך", "סלקא", "דעתיך", "אמינא", "הואיל", "ופרץ", "ביה", "בההוא", "מינא", "פרץ", "ביה", "לא", "שנא", "גדולים", "דידיה", "ולא", "שנא", "קטנים", "דידיה", "קמ\"ל", "דלא", "הוי", "מועד"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev payFull (muadForVictim zevidDefault : Bool) := muadForVictim || zevidDefault

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 3 = ["רב", "זביד", "דייק"]) else
  if p = «rav-pappa» then decide ((words.drop 55).take 4 = ["ורב", "פפא", "אמר", "לך"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 7 = ["דאפי'", "מקטנים", "לגדולים", "נמי", "מסתמא", "הוי", "מועד"]) ∧
    (payFull false z = true ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 78).take 4 = ["קמ\"ל", "דלא", "הוי", "מועד"]) ∧
    (payFull m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ForewarnedForSmallNotLarge
