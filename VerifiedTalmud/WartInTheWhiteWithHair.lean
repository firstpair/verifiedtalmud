import VerifiedTalmud.Catalog
/-! 40b:15. There are no blemishes in the white of the eye. The first flag marks the white, the second a wart with hair. Both speak of the white: a wart with hair is a blemish, one without hair is not. ר"ל is Reish Lakish. -/
namespace Talmud.WartInTheWhiteWithHair
open Catalog

def words : List String := ["והא", "אין", "מומין", "בלבן", "אלא", "אידי", "ואידי", "בלבן", "ואמר", "ר\"ל", "לא", "קשיא", "הא", "דאית", "בה", "שער", "הא", "דלית", "בה", "שער:"]

abbrev blemish (inWhite hasHair : Bool) : Bool := !inWhite || hasHair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["והא", "אין", "מומין", "בלבן"]) ∧
    (blemish true false = false ∧ blemish false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 4 = ["הא", "דאית", "בה", "שער"]) ∧
    (blemish true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WartInTheWhiteWithHair
