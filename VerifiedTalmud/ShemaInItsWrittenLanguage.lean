import VerifiedTalmud.Catalog
/-! 13a:25–27. The flags mark Rabbi’s view and a recitation in Hebrew. On his view the words must be said as they are written. The same flags. On their view Shema may be recited in any language one understands. -/
namespace Talmud.ShemaInItsWrittenLanguage
open Catalog

def paragraph25 : List String := ["ת\"ר", "ק\"ש", "ככתבה", "דברי", "רבי", "וחכ\"א", "בכל", "לשון"]
def paragraph26 : List String := ["מ\"ט", "דרבי", "אמר", "קרא", "והיו", "בהוייתן", "יהו"]
def paragraph27 : List String := ["ורבנן", "מאי", "טעמייהו", "אמר", "קרא", "שמע", "בכל", "לשון", "שאתה", "שומע"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27
abbrev validLanguage (rabiView hebrew : Bool) : Bool := hebrew || !rabiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["ככתבה", "דברי", "רבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 3 = ["והיו", "בהוייתן", "יהו"]) ∧
    (validLanguage true false = false ∧ validLanguage true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 5 = ["שמע", "בכל", "לשון", "שאתה", "שומע"]) ∧
    (validLanguage false h = true ∧ (validLanguage r false = true → r = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.ShemaInItsWrittenLanguage
