import VerifiedTalmud.Catalog
/-! 49b:9–11. Rava derives it from the verse “as it is taken off from the ox of the peace offering”. The flag marks a verse as the source. It was needed so the rule counts as written explicitly; otherwise a matter learned by juxtaposition would teach by juxtaposition. The flags mark learning by juxtaposition and an explicit text. -/
namespace Talmud.RavaDerivesFromTheBullOfThePeace
open Catalog

def paragraph9 : List String := ["רבא", "אמר", "מהכא", "דכתיב", "(ויקרא", "ד,", "י)", "כאשר", "יורם", "משור", "זבח", "השלמים", "למאי", "הלכתא", "אי", "ליותרת", "הכבד", "ושתי", "הכליות", "בגופיה", "כתיב"]
def paragraph10 : List String := ["(אמר", "רב", "פפא)", "משום", "דבעי", "אגמורי", "יותרת", "הכבד", "ושתי", "הכליות", "מפר", "העלם", "דבר", "של", "צבור", "לשעירי", "עבודת", "כוכבים", "בגופיה", "לא", "כתיב", "ומפר", "כהן", "משיח", "הוא", "דגמר"]
def paragraph11 : List String := ["להכי", "איצטריך", "כאשר", "יורם", "דניהוי", "כמאן", "דכתב", "בגופיה", "ולא", "ניהוי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev learnedTeaches (byJuxtaposition : Bool) (writtenExplicitly : Bool) : Bool := !byJuxtaposition || writtenExplicitly
abbrev source (p : Person) (fromVerse : Bool) : Bool := decide (p = «rava») && fromVerse

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["רבא", "אמר", "מהכא", "דכתיב"]) ∧
    (source «rava» v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 4 = ["להכי", "איצטריך", "כאשר", "יורם"]) ∧
    (learnedTeaches true e = e ∧ learnedTeaches false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavaDerivesFromTheBullOfThePeace
