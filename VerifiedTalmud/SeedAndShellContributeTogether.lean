import VerifiedTalmud.Catalog
/-! 119b:9. The teaching lists wheat, barley and lentils, each with its protective shell. The model treats their contributions in common units. Assume the grain alone falls short. As the edition explains, the shell joins it, so the shell must cover at least the shortfall. -/
namespace Talmud.SeedAndShellContributeTogether
open Catalog

def words : List String := ["ת\"ש", "דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "(אשר", "יזרע)", "כדרך", "שבני", "אדם", "מוציאין", "לזריעה", "חטה", "בקליפתה", "ושעורה", "בקליפתה", "ועדשים", "בקליפתן"]

abbrev combined (grain shell : Nat) := grain + shell
abbrev examples := ["wheat","barley","lentils"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 6 = ["חטה", "בקליפתה", "ושעורה", "בקליפתה", "ועדשים", "בקליפתן"]) ∧
    (examples.Nodup ∧ examples.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g s t : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 5 = ["כדרך", "שבני", "אדם", "מוציאין", "לזריעה"]) ∧
    (g < t → (t ≤ combined g s ↔ t - g ≤ s)) := by
  refine ⟨by decide, ?_⟩
  unfold combined; omega

end Talmud.SeedAndShellContributeTogether
