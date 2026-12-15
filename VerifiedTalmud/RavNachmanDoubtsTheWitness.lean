import VerifiedTalmud.Catalog
/-! 31a:29. The flags mark that she could have kept quiet and that she spoke anyway. Rava objects to Rav Naḥman, who in this version did not believe her, that if she had wanted to she could have said nothing. Rava objects to Rav Naḥman; the two are different Sages. -/
namespace Talmud.RavNachmanDoubtsTheWitness
open Catalog

def words : List String := ["איכא", "דאמרי", "לא", "הימנה", "רב", "נחמן", "אמר", "ליה", "רבא", "לרב", "נחמן", "והא", "אי", "בעיא"]

abbrev credible (couldHaveSilenced spokeAnyway : Bool) : Bool := couldHaveSilenced && spokeAnyway
abbrev objector : Person := «rava»
abbrev doubter : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["לא", "הימנה", "רב", "נחמן"]) ∧
    (credible true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["אמר", "ליה", "רבא", "לרב", "נחמן", "והא", "אי", "בעיא"]) ∧
    (objector = «rava» ∧ doubter = «rav-nachman-b-yaakov» ∧ objector ≠ doubter) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavNachmanDoubtsTheWitness
