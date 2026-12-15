import VerifiedTalmud.Catalog
/-! 76b:5. The Gemara asks whether Abaye and Rava state their view like Rabbi, Rabbi Yehuda HaNasi; anyone the model marks as a speaker is Abaye or Rava. The question is raised as a suggestion that they follow Rabbi rather than the Rabbis; the flag marks following Rabbi. -/
namespace Talmud.AbayeAndRavaLikeRabbi
open Catalog

def words : List String := ["לימא", "אביי", "ורבא", "דאמרי", "כרבי"]

abbrev speakers (p : Person) : Bool := decide (p = «abaye») || decide (p = «rava»)
abbrev likeRabbi (followsRabbi : Bool) : Bool := followsRabbi

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 2).take 2 = ["ורבא", "דאמרי"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["לימא", "אביי", "ורבא", "דאמרי", "כרבי"]) ∧
    (∀ p : Person, speakers p = true → p = «abaye» ∨ p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  simp only [speakers, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 2).take 3 = ["ורבא", "דאמרי", "כרבי"]) ∧
    (likeRabbi true = true ∧ likeRabbi false = false ∧ likeRabbi r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayeAndRavaLikeRabbi
