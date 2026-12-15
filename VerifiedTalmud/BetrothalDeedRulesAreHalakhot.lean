import VerifiedTalmud.Catalog
/-! 9a:9–10. The first flag says the object is a field, the second that it is a daughter given in betrothal; the reading “they shall acquire” is extended from fields to “I gave my daughter”. The flag says a verse is cited. Rava says these are traditional halakhot that the Rabbis merely supported on verses, so for him the verse is not their source. -/
namespace Talmud.BetrothalDeedRulesAreHalakhot
open Catalog

def paragraph9 : List String := ["התם", "נמי", "כתיב", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "קרי", "ביה", "יקנו", "מאי", "טעמא", "קרית", "ביה", "יקנו", "משום", "דכתיב", "ומכר", "ה\"נ", "קרי", "ביה", "כי", "יקח", "דכתיב", "(דברים", "כב,", "טז)", "את", "בתי", "נתתי", "לאיש", "הזה"]
def paragraph10 : List String := ["אלא", "אמר", "רבא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי", "ואיבעית", "אימא", "התם", "נמי", "כתיב", "(ירמיהו", "לב,", "יא)", "ואקח", "את", "ספר", "המקנה"]

def words : List String := paragraph9 ++ paragraph10
abbrev acquiresByDeed (field daughter : Bool) : Bool := field || daughter
abbrev fromVerse (p : Person) (hasSupport : Bool) : Bool := if p = «rava» then false else hasSupport

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["שדות", "בכסף", "יקנו"]) ∧
    (acquiresByDeed a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 8 = ["אלא", "אמר", "רבא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי"]) ∧
    (fromVerse «rava» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothalDeedRulesAreHalakhot
