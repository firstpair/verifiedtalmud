import VerifiedTalmud.Catalog
/-! 50b:3–4. The first flag marks the view that the bull is an individual offering, the second that others are partners in it. Substitution applies to an individual’s offering and not to a communal or partnered one. The asker is written רבי (אליעזר), which the English reads as Rabbi Elazar; the Sage is left unnamed. The first flag marks following the one who consecrates (the High Priest), the second that the bull atones for the whole community of priests. If we follow the consecrator, substitution works; if we follow those atoned for, it works only when the atonement is not communal. -/
namespace Talmud.SubstitutionWithTheYomKippurBull
open Catalog

def paragraph3 : List String := ["גופא", "בעי", "רבי", "(אליעזר)", "לדברי", "האומר", "פר", "יוה\"כ", "קרבן", "יחיד", "עושה", "תמורה", "או", "אינו", "עושה", "תמורה", "מאי", "קא", "מיבעיא", "ליה"]
def paragraph4 : List String := ["אי", "בתר", "מקדיש", "אזלינן", "אי", "בתר", "מתכפר", "אזלינן"]

def words : List String := paragraph3 ++ paragraph4
abbrev canSubstitute (individualOffering partners : Bool) := individualOffering && !partners
abbrev substitutes (followConsecrator communalAtonement : Bool) := followConsecrator || !communalAtonement

theorem textualCase (p : Bool) :
    ((words.drop 6).take 10 = ["פר", "יוה\"כ", "קרבן", "יחיד", "עושה", "תמורה", "או", "אינו", "עושה", "תמורה"]) ∧
    (canSubstitute true false = true ∧ canSubstitute true true = false ∧ canSubstitute false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    ((words.drop 20).take 8 = ["אי", "בתר", "מקדיש", "אזלינן", "אי", "בתר", "מתכפר", "אזלינן"]) ∧
    (substitutes true c = true ∧ substitutes false true = false ∧ substitutes false false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SubstitutionWithTheYomKippurBull
