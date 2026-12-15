import VerifiedTalmud.Catalog
/-! 55a:4–9. Choose quality for a present priest and preservation for an absent one. Assume customary drying allows preservation. Under Pappa’s single-author reading, require the opening local limitation and the closing exclusion of dried figs. -/
namespace Talmud.TwoSettingsForFreshAndDriedFigs
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "תורמין", "תאנים", "על", "הגרוגרות", "במקום", "שרגילין", "לעשות", "תאנים", "גרוגרות", "ולא", "גרוגרות", "על", "תאנים", "ואפילו", "במקום", "שרגילין", "לעשות", "תאנים", "גרוגרות"]
def paragraph5 : List String := ["אמר", "מר", "תורמין", "תאנים", "על", "הגרוגרות", "במקום", "שרגילין", "לעשות", "תאנים", "גרוגרות", "במקום", "שרגילין", "אין", "במקום", "שאין", "רגילין", "לא"]
def paragraph6 : List String := ["היכי", "דמי", "אי", "דאיכא", "כהן", "מקום", "שאינו", "רגיל", "אמאי", "לא", "והתנן", "מקום", "שיש", "כהן", "תורם", "מן", "היפה"]
def paragraph7 : List String := ["אלא", "פשיטא", "דליכא", "כהן", "אימא", "סיפא", "ולא", "גרוגרות", "על", "התאנים", "ואפילו", "במקום", "שרגיל", "לעשות", "תאנים", "גרוגרות", "ואי", "דליכא", "כהן", "אמאי", "לא", "והתנן", "מקום", "שאין", "כהן", "תורם", "מן", "המתקיים", "אלא", "פשיטא", "דאיכא", "כהן"]
def paragraph8 : List String := ["רישא", "דליכא", "כהן", "סיפא", "דאיכא", "כהן", "אין", "רישא", "דליכא", "כהן", "סיפא", "דאיכא", "כהן"]
def paragraph9 : List String := ["אמר", "רב", "פפא", "שמע", "מינה", "דחקינן", "ומוקמינן", "מתניתין", "בתרי", "טעמי", "ולא", "מוקמינן", "בתרי", "תנאי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev freshAllowed (priest dries : Bool) := priest || dries
abbrev driedAllowed (priest : Bool) := !priest
abbrev fits (opening closing : Bool) := !freshAllowed opening false && !driedAllowed closing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 102).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 9 = ["תורמין", "תאנים", "על", "הגרוגרות", "במקום", "שרגילין", "לעשות", "תאנים", "גרוגרות"] ∧
     (words.drop 50).take 6 = ["מקום", "שיש", "כהן", "תורם", "מן", "היפה"] ∧
     (words.drop 78).take 6 = ["מקום", "שאין", "כהן", "תורם", "מן", "המתקיים"]) ∧
    (freshAllowed p true ≠ freshAllowed p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 88).take 6 = ["רישא", "דליכא", "כהן", "סיפא", "דאיכא", "כהן"] ∧
     (words.drop 101).take 14 = ["אמר", "רב", "פפא", "שמע", "מינה", "דחקינן", "ומוקמינן", "מתניתין", "בתרי", "טעמי", "ולא", "מוקמינן", "בתרי", "תנאי"]) ∧
    (fits a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoSettingsForFreshAndDriedFigs
