import VerifiedTalmud.Catalog
/-! 74a:11. The first flag says the wine was actually poured as a libation (not merely gentile wine), the second that it mixed as liquid into wine rather than as a closed barrel among barrels. Rav Naḥman forbids wine mixed into wine and permits a barrel among barrels. “Rabbi Naḥman” in the abbreviation is taken as Rav Naḥman. Ordinary gentile wine mixed with wine is permitted, even liquid into liquid. -/
namespace Talmud.LibationWineMixedWithWine
open Catalog

def words : List String := ["א\"ר", "נחמן", "הלכה", "למעשה", "יי\"נ", "יין", "ביין", "אסור", "חבית", "בחבית", "מותר", "סתם", "יין", "אפי'", "יין", "ביין", "מותר:"]

abbrev forbiddenMix (actualLibation wineInWine : Bool) : Bool := actualLibation && wineInWine

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["נחמן", "הלכה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["יין", "ביין", "אסור", "חבית", "בחבית", "מותר"]) ∧
    (forbiddenMix true true = true ∧ forbiddenMix true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 6 = ["סתם", "יין", "אפי'", "יין", "ביין", "מותר:"]) ∧
    (forbiddenMix false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LibationWineMixedWithWine
