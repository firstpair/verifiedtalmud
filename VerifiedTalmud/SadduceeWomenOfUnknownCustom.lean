import VerifiedTalmud.Catalog
/-! 33b:16–17. She is like an Israelite until she is known to follow her fathers’ ways; the second flag marks that her custom is known. An unspecified Sadducee woman is like a Samaritan; only one known to follow Israel’s ways is like an Israelite. -/
namespace Talmud.SadduceeWomenOfUnknownCustom
open Catalog

def paragraph16 : List String := ["גמ׳", "איבעיא", "להו", "סתמא", "מאי", "ת\"ש", "בנות", "צדוקין", "בזמן", "שנוהגות", "ללכת", "בדרכי", "אבותיהן", "הרי", "הן", "ככותיות", "הא", "סתמא", "כישראלית", "אימא", "סיפא", "פרשו", "ללכת", "בדרכי", "ישראל", "הרי", "הן", "כישראלית", "הא", "סתמא", "ככותיות", "אלא", "מהא", "ליכא", "למשמע", "מיניה"]
def paragraph17 : List String := ["ת\"ש", "דתנן", "ר'", "יוסי", "אומר", "לעולם", "הן", "כישראלית", "עד", "שיפרשו", "ללכת", "בדרכי", "אבותיהן", "מכלל", "דת\"ק", "סבר", "סתמא", "ככותיות", "ש\"מ"]

def words : List String := paragraph16 ++ paragraph17
abbrev israeliteYose (followsFathers known : Bool) := !(followsFathers && known)
abbrev israeliteTanna (followsIsrael known : Bool) := followsIsrael && known

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 39).take 3 = ["יוסי", "אומר", "לעולם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 8 = ["לעולם", "הן", "כישראלית", "עד", "שיפרשו", "ללכת", "בדרכי", "אבותיהן"]) ∧
    (israeliteYose f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 51).take 3 = ["סבר", "סתמא", "ככותיות"]) ∧
    (israeliteTanna i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SadduceeWomenOfUnknownCustom
