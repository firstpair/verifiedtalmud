import VerifiedTalmud.Catalog
/-! 12a:1–2. The outer altar’s ashes are covered by “and he shall put it beside the altar”. The first flag marks the outer altar, the second a derivation for the inner one. The verse about the bird’s crop is not needed for the outer altar, so it is applied to the inner altar. ר״א is Rabbi Elazar, the Amora rabbi-elazar-b-pedat, as the English and the Amoraic context show. -/
namespace Talmud.AshesOfTheInnerAltar
open Catalog

def paragraph1 : List String := ["מזבח", "החיצון", "דכתיב", "ביה", "(ויקרא", "ו,", "ג)", "ושמו", "אצל", "המזבח", "מזבח", "הפנימי", "מנלן"]
def paragraph2 : List String := ["אמר", "ר\"א", "דאמר", "קרא", "(ויקרא", "א,", "טז)", "והסיר", "את", "מוראתו", "בנוצתה", "אם", "אינו", "ענין", "למזבח", "החיצון", "תנהו", "ענין", "למזבח", "הפנימי"]

def words : List String := paragraph1 ++ paragraph2
abbrev misuseApplies (outerAltar innerDerived : Bool) : Bool := outerAltar || innerDerived
abbrev deriver : Person := «rabbi-elazar-b-pedat»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 2 = ["אמר", "ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 6 = ["ושמו", "אצל", "המזבח", "מזבח", "הפנימי", "מנלן"]) ∧
    (misuseApplies true false = true ∧ misuseApplies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 9 = ["אם", "אינו", "ענין", "למזבח", "החיצון", "תנהו", "ענין", "למזבח", "הפנימי"]) ∧
    (deriver = «rabbi-elazar-b-pedat» ∧ misuseApplies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshesOfTheInnerAltar
