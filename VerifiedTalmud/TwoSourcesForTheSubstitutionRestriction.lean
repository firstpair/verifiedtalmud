import VerifiedTalmud.Catalog
/-! 3a:8–9. The baraita reads the substitution law in light of the opening address of the chapter. Compare the two mentions of the animal tithe, allowing the preposition and conjunction to differ. -/
namespace Talmud.TwoSourcesForTheSubstitutionRestriction
open Catalog

def paragraph8 : List String := ["ואין", "עושין", "תמורה", "דכתיב", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "וכתיב", "בריש", "ענין", "(ויקרא", "כז,", "ב)", "דבר", "אל", "בני", "ישראל", "(לאמר)", "איש", "כי", "יפליא", "נדר", "בערכך"]
def paragraph9 : List String := ["לישנא", "אחרינא", "ואין", "עושין", "תמורה", "מ\"ט", "דאיתקשא", "תמורת", "בהמה", "למעשר", "בהמה", "ומעשר", "בהמה", "למעשר", "דגן", "וגבי", "מעשר", "דגן", "כתיב", "(במדבר", "יח,", "כד)", "(כל)", "[כי", "את]", "מעשר", "בני", "ישראל", "אשר", "ירימו", "לה'", "בני", "ישראל", "ולא", "עובדי", "כוכבי'"]

def words : List String := paragraph8 ++ paragraph9
abbrev direct := (paragraph8.drop 17).take 4
abbrev chain := (paragraph9.drop 7).take 9

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואין", "עושין", "תמורה"] ∧
     (words.drop 17).take 4 = ["דבר", "אל", "בני", "ישראל"]) ∧
    (direct = ["דבר","אל","בני","ישראל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["לישנא", "אחרינא", "ואין", "עושין", "תמורה"] ∧
     (words.drop 34).take 8 = ["תמורת", "בהמה", "למעשר", "בהמה", "ומעשר", "בהמה", "למעשר", "דגן"]) ∧
    (chain.take 4 = ["תמורת","בהמה","למעשר","בהמה"] ∧ (chain.drop 4).take 4 = ["ומעשר","בהמה","למעשר","דגן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSourcesForTheSubstitutionRestriction
