import VerifiedTalmud.Catalog
/-! 33a:10. Third 0 is the lowest third of the doorpost, 1 the middle, 2 the upper; the flag says the ruling follows Rabbi Yosei, who compares the doorpost to the upper arm. Rav Huna son of Rav Natan says Shmuel follows Rabbi Yosei. For Rabbi Yehuda the whole entrance between a handbreadth from the ground and a handbreadth from the lintel is fit, so any third will do. -/
namespace Talmud.MezuzaAtTheUpperThird
open Catalog

def words : List String := ["אמר", "ר\"ה", "בריה", "דרב", "נתן", "לעולם", "כרבי", "יוסי"]

abbrev fitPlace (yoseiView : Bool) (third : Nat) : Bool := if yoseiView then third == 2 else third ≤ 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 1).take 4 = ["ר\"ה", "בריה", "דרב", "נתן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 3 = ["לעולם", "כרבי", "יוסי"]) ∧
    (fitPlace true 2 = true ∧ fitPlace true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 3 = ["בריה", "דרב", "נתן"]) ∧
    (fitPlace false 0 = true ∧ fitPlace false 1 = true ∧ fitPlace false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MezuzaAtTheUpperThird
