import VerifiedTalmud.Catalog
/-! 22a:1–2. The flag says whether it is a tereifa. Rabbi Meir excludes unconsecrated meat slaughtered in the courtyard. -/
namespace Talmud.ThrowItToTheDog
open Catalog

def paragraph1 : List String := ["אותו", "אתה", "משליך", "לכלב", "ואי", "אתה", "משליך", "לכלב", "כל", "איסורין", "שבתורה", "ור'", "מאיר", "אותו", "אתה", "משליך", "לכלב", "ואי", "אתה", "משליך", "לכלב", "חולין", "שנשחטו", "בעזרה"]
def paragraph2 : List String := ["ואידך", "חולין", "שנשחטו", "בעזרה", "לאו", "דאורייתא", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev benefitPermitted2325 (tereifa : Bool) := tereifa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["ור'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אותו", "אתה", "משליך", "לכלב"]) ∧
    (benefitPermitted2325 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 7 = ["ואי", "אתה", "משליך", "לכלב", "כל", "איסורין", "שבתורה"]) ∧
    (benefitPermitted2325 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrowItToTheDog
