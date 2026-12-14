import VerifiedTalmud.Catalog
/-! 30b:8–10. The first flag marks a vow from noladim, the second a person among the noladim. The first Tanna forbids whoever the vow from noladim covers. The flags are as before: for Rebbi Meir each word forbids only its own class. -/
namespace Talmud.VowFromTheBornAndTheToBeBorn
open Catalog

def paragraph8 : List String := ["מתני׳", "הנודר", "מן", "הילודים", "מותר", "בנולדים", "מן", "הנולדים", "אסור", "מן", "הילודים", "רבי", "מאיר", "מתיר", "אף", "בילודים", "וחכמים", "אומרים", "לא", "נתכוון", "זה", "אלא", "במי", "שדרכו", "להיוולד"]
def paragraph9 : List String := ["גמ׳", "לרבי", "מאיר", "ולא", "מיבעיא", "נולדים", "אלא", "ממאן", "אסור"]
def paragraph10 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "הנודר", "מן", "הילודים", "מותר", "בנולדים", "מן", "הנולדים", "אסור", "בילודים", "רבי", "מאיר", "אומר", "אף", "הנודר", "מן", "הנולדים", "מותר", "בילודים", "כי", "היכי", "דנודר", "מן", "הילודים", "מותר", "בנולדים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev forbiddenWith (vowFromNoladim targetNoladim : Bool) := vowFromNoladim || !targetNoladim
abbrev meirForbidden (vowFromNoladim targetNoladim : Bool) := vowFromNoladim == targetNoladim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 3 = ["רבי", "מאיר", "מתיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["הנודר", "מן", "הילודים", "מותר", "בנולדים"]) ∧
    (forbiddenWith false t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 9 = ["רבי", "מאיר", "אומר", "אף", "הנודר", "מן", "הנולדים", "מותר", "בילודים"]) ∧
    (meirForbidden true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VowFromTheBornAndTheToBeBorn
