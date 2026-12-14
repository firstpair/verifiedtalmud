import VerifiedTalmud.Catalog
/-! 44b:9. First flag: a match was arranged before; second: the minor betrothed herself. Only with an arranged match is the concern relevant. Without an arranged match there is no concern, whatever she did. -/
namespace Talmud.BetrothedHerselfAfterAMatchWasArranged
open Catalog

def words : List String := ["אמר", "ר\"נ", "והוא", "ששדכו"]

abbrev concern (arrangedMatch betrothedHerself : Bool) : Bool := arrangedMatch && betrothedHerself

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["ר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 2 = ["והוא", "ששדכו"]) ∧
    (concern true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 1 = ["ששדכו"]) ∧
    (concern false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothedHerselfAfterAMatchWasArranged
