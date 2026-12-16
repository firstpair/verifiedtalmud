import VerifiedTalmud.Catalog
/-! 26a:30. This introduction places Rava in the questioner’s role. The content follows on 26b. The second position is Rav Naḥman. No ruling is inferred from the introduction. -/
namespace Talmud.RavasQuestionToRavNahman
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן"]

abbrev exchange119 := («rava»,«rav-nachman-b-yaakov»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["בעא", "מיניה", "רבא"]) ∧
    (exchange119.1 = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 2 = ["מרב", "נחמן"]) ∧
    (exchange119.2 = «rav-nachman-b-yaakov» ∧ exchange119.1 ≠ exchange119.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasQuestionToRavNahman
