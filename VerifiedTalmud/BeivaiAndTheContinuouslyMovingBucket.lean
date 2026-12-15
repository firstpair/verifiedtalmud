import VerifiedTalmud.Catalog
/-! 18a:7–8. In the proposed counterexample continuous impetus permits the full award regardless of which timing theory one adopts. Hold the initial act fixed. Only without continuous impetus do the two modeled grounds yield different predictions. This does not decide the underlying dilemma. -/
namespace Talmud.BeivaiAndTheContinuouslyMovingBucket
open Catalog

def paragraph7 : List String := ["אלא", "לאו", "רבנן", "היא", "ש\"מ", "בתר", "מעיקרא", "אזלינן"]
def paragraph8 : List String := ["אמר", "רב", "ביבי", "בר", "אביי", "דקאזיל", "מיניה", "מיניה"]

def words : List String := paragraph7 ++ paragraph8
abbrev full (followInitial continuous : Bool) := followInitial || continuous

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 9).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 4).take 4 = ["ש\"מ", "בתר", "מעיקרא", "אזלינן"] ∧
     (words.drop 13).take 3 = ["דקאזיל", "מיניה", "מיניה"]) ∧
    (full t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 0).take 4 = ["אלא", "לאו", "רבנן", "היא"] ∧
     (words.drop 8).take 5 = ["אמר", "רב", "ביבי", "בר", "אביי"]) ∧
    ((full true c ≠ full false c) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BeivaiAndTheContinuouslyMovingBucket
