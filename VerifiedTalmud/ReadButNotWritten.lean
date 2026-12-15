import VerifiedTalmud.Catalog
/-! 37b:9–10. The flags mark that a word is read and that it is written. Words read but not written are part of the tradition from Sinai. Written but not read: the reverse class. -/
namespace Talmud.ReadButNotWritten
open Catalog

def paragraph9 : List String := ["קריין", "ולא", "כתיבן", "פרת", "דבלכתו", "(שמואל", "ב", "ח,", "ג)", "איש", "דכאשר", "ישאל", "איש", "בדבר", "האלהים", "(שמואל", "ב", "טז,", "כג)", "באים", "דונבנתה", "(ירמיהו", "לא,", "לח)", "לה", "דפליטה", "(ירמיהו", "נ,", "כט)", "את", "דהגד", "הוגד", "(רות", "ב,", "יא)", "אלי", "דהגורן", "(רות", "ג,", "ה)", "אלי", "דהשעורים", "(רות", "ג,", "יז)", "הלין", "קריין", "ולא", "כתבן"]
def paragraph10 : List String := ["וכתבן", "ולא", "קריין", "נא", "דיסלח", "(מלכים", "ב", "ה,", "יח)"]

def words : List String := paragraph9 ++ paragraph10
abbrev keriOnly (read written : Bool) : Bool := read && !written
abbrev ketivOnly (read written : Bool) : Bool := written && !read

theorem textualCase (r w : Bool) :
    ((words.drop 0).take 3 = ["קריין", "ולא", "כתיבן"]) ∧
    (keriOnly r w = true ↔ r = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

theorem consequence (r w : Bool) :
    ((words.drop 49).take 3 = ["וכתבן", "ולא", "קריין"]) ∧
    (ketivOnly r w = true ↔ w = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.ReadButNotWritten
