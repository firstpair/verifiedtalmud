import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6b:14–16. A true flag marks that creature. The supporting verse is cited by Rava bar Yishmael or, in another version, Rav Yeimar bar Shelemya. The holes must be on two sides of a river with no bridge, plank or rope between them. -/
namespace Talmud.MoleWithoutEyes
open Catalog

def paragraph14 : List String := ["גמ׳", "מאי", "אישות", "אמר", "רב", "יהודה", "בריה", "שאין", "לה", "עינים", "אמר", "רבא", "בר", "ישמעאל", "ואיתימא", "רב", "יימר", "בר", "שלמיא", "מאי", "קרא", "(תהלים", "נח,", "ט)", "כמו", "שבלול", "תמס", "יהלך", "נפל", "אשת", "בל", "חזו", "שמש"]
def paragraph15 : List String := ["ת\"ר", "צדין", "את", "האישות", "ואת", "העכברים", "משדה", "הלבן", "ומשדה", "האילן", "כדרכו", "ומחריבין", "חורי", "נמלים", "כיצד", "מחריבין", "רשב\"ג", "אומר", "מביא", "עפר", "מחור", "זה", "ונותן", "לתוך", "חור", "זה", "והן", "חונקין", "זה", "את", "זה"]
def paragraph16 : List String := ["אמר", "רב", "יימר", "בר", "שלמיא", "משמיה", "דאביי", "והוא", "דקאי", "בתרי", "עברי", "נהרא", "והוא", "דליכא", "גשרא", "והוא", "דליכא", "גמלא", "והוא", "דליכא", "מצרא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev hasEyes (mole : Bool) := !mole
abbrev works (acrossRiver bridge plank rope : Bool) := acrossRiver && !bridge && !plank && !rope

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 15).take 4 = ["רב", "יימר", "בר", "שלמיא"]) else
  if p = «abaye» then decide ((words.drop 70).take 1 = ["דאביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["בריה", "שאין", "לה", "עינים"]) ∧
    (hasEyes m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 14 = ["והוא", "דקאי", "בתרי", "עברי", "נהרא", "והוא", "דליכא", "גשרא", "והוא", "דליכא", "גמלא", "והוא", "דליכא", "מצרא"]) ∧
    (works a b c d = true ↔ a = true ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.MoleWithoutEyes
