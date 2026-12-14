import VerifiedTalmud.Catalog
/-! 147b:10. Rabbi Ḥelbo says the wine of Phrygia and the water of Deyomset cost Israel ten tribes; of twelve, two remained. The first flag marks the wine of Phrygia and the second the baths of Deyomset. Rabbi Ḥelbo names the two together. -/
namespace Talmud.WineOfPhrygiaAndTheTenTribes
open Catalog

def words : List String := ["אמר", "רבי", "חלבו", "חמרא", "דפרוגייתא", "ומיא", "דדיומסת", "קיפחו", "עשרת", "השבטים", "מישראל"]

abbrev tribesLeft (tribes lost : Nat) : Nat := tribes - lost
abbrev deprived (wine baths : Bool) := wine && baths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "חלבו"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 7).take 4 = ["קיפחו", "עשרת", "השבטים", "מישראל"]) ∧
    (tribesLeft 12 10 = 2 ∧ tribesLeft t 0 = t) := by
  refine ⟨by decide, ?_⟩
  unfold tribesLeft
  omega

theorem consequence (w b : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 3).take 4 = ["חמרא", "דפרוגייתא", "ומיא", "דדיומסת"]) ∧
    (deprived w b = true ↔ w = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.WineOfPhrygiaAndTheTenTribes
