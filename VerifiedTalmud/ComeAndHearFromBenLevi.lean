import VerifiedTalmud.Catalog
/-! 22b:8. “Come and hear” introduces a proof from a named authority. The first flag marks the formula, the second a named source. The resolution is drawn from a statement of Rabbi Yehoshua ben Levi. -/
namespace Talmud.ComeAndHearFromBenLevi
open Catalog

def words : List String := ["תא", "שמע", "דאמר", "רבי", "יהושע", "בן", "לוי"]

abbrev proofOffered (comeAndHear namedSource : Bool) : Bool := comeAndHear && namedSource
abbrev resolver : Person := «rabbi-yehoshua-b-levi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 2 = ["תא", "שמע"]) ∧
    (proofOffered true true = true ∧ proofOffered c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 5 = ["דאמר", "רבי", "יהושע", "בן", "לוי"]) ∧
    (resolver = «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComeAndHearFromBenLevi
