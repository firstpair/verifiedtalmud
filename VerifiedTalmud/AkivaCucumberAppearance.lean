import VerifiedTalmud.Catalog
/-! 67a:17. Hold the appearance fixed as in Rabbi Akiva’s report from Rabbi Yehoshua. Actual distinguishes an act from an illusion. A function receiving the same observation cannot reproduce both judgments. -/
namespace Talmud.AkivaCucumberAppearance
open Catalog

def words : List String := ["המכשף", "העושה", "מעשה", "חייב", "ולא", "האוחז", "את", "העינים", "ר\"ע", "אומר", "משום", "ר'", "יהושע", "שנים", "לוקטין", "קשואין", "אחד", "לוקט", "פטור", "ואחד", "לוקט", "חייב", "העושה", "מעשה", "חייב", "האוחז", "את", "העינים", "פטור:"]

abbrev liableInExample (p : Person) (actual : Bool) := decide (p = «rabbi-yehoshua-b-hananyah») && actual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 1 = ["יהושע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 5 = ["ר\"ע", "אומר", "משום", "ר'", "יהושע"] ∧
     (words.drop 16).take 6 = ["אחד", "לוקט", "פטור", "ואחד", "לוקט", "חייב"]) ∧
    (liableInExample «rabbi-yehoshua-b-hananyah» a ≠ liableInExample «rabbi-yehoshua-b-hananyah» b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 7 = ["העושה", "מעשה", "חייב", "האוחז", "את", "העינים", "פטור:"]) ∧
    (¬ ∃ classify : Bool → Bool, ∀ actual, classify true = liableInExample «rabbi-yehoshua-b-hananyah» actual) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have clash := (h true).symm.trans (h false)
  exact Bool.noConfusion clash

end Talmud.AkivaCucumberAppearance
