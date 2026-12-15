import VerifiedTalmud.Catalog
/-! 23b:8. Restrict leaven to Passover and ox to the ox sentenced to stoning. The issue is benefit. Courtyard denotes nonsacred animals slaughtered there. No inference is made about rabbinic restrictions. -/
namespace Talmud.AbbahusReadingOfTheExclusion
open Catalog

def words : List String := ["רבי", "אבהו", "סבר", "אותו", "למעוטי", "הני", "חולין", "שנשחטו", "בעזרה", "לאו", "דאורייתא", "נינהו"]

inductive CaseKind where | leaven | ox | courtyard deriving DecidableEq
abbrev excluded (k : CaseKind) := k = .leaven ∨ k = .ox

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 6 = ["רבי", "אבהו", "סבר", "אותו", "למעוטי", "הני"]) ∧
    (excluded .leaven ∧ excluded .ox) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : CaseKind) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 6 = ["חולין", "שנשחטו", "בעזרה", "לאו", "דאורייתא", "נינהו"]) ∧
    (¬ excluded k ↔ k = .courtyard) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.AbbahusReadingOfTheExclusion
