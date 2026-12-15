import VerifiedTalmud.Catalog
/-! 97b:8–9. The first flag marks a knife, the second an offering likened to the burnt offering. Just as the burnt offering requires a utensil, so do all offerings. Abraham took the knife for the ram offered as a burnt offering in place of his son, so the utensil is a knife. -/
namespace Talmud.AbrahamTookTheKnife
open Catalog

def paragraph8 : List String := ["[לעולה]", "כי", "עולה", "מה", "עולה", "טעונה", "כלי", "אף", "כל", "טעונה", "כלי", "מאי", "כלי", "אילימא", "מזרק", "בשלמי", "ציבור", "נמי", "כתיב", "בהו", "(שמות", "כד,", "ו)", "ויקח", "משה", "חצי", "הדם", "וישם", "באגנות"]
def paragraph9 : List String := ["אלא", "דסכין", "ועולה", "גופה", "מנלן", "דכתיב", "(בראשית", "כב,", "י)", "וישלח", "אברהם", "את", "ידו", "ויקח", "את", "המאכלת", "והתם", "עולה", "הוא", "דכתיב", "(בראשית", "כב,", "יג)", "ויעלהו", "לעולה", "תחת", "בנו"]

def words : List String := paragraph8 ++ paragraph9
abbrev validTool (knife likeBurntOffering : Bool) : Bool := knife || !likeBurntOffering
abbrev exemplar : Person := «abraham»

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 39).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 3).take 8 = ["מה", "עולה", "טעונה", "כלי", "אף", "כל", "טעונה", "כלי"]) ∧
    (validTool false true = false ∧ validTool true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     (words.drop 38).take 7 = ["וישלח", "אברהם", "את", "ידו", "ויקח", "את", "המאכלת"]) ∧
    (exemplar = «abraham» ∧ validTool true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbrahamTookTheKnife
