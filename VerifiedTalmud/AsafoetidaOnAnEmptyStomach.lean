import VerifiedTalmud.Catalog
/-! 59a:2. Count the shekel-weights eaten and mark an empty stomach. Rav Yehuda: three shekel-weights on an empty stomach make the skin peel. Count the weights and mark that he sat in water. Rabbi Abbahu ate only one, and had he not sat in water his skin would have peeled. -/
namespace Talmud.AsafoetidaOnAnEmptyStomach
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "האי", "מאן", "דאכל", "תלתא", "תקלי", "חלתית", "אליבא", "ריקנא", "מישתלח", "משכיה", "אמר", "ר'", "אבהו", "בדידי", "הוה", "עובדא", "ואכלי", "חד", "תקלא", "חלתיתא", "ואי", "לא", "דיתבי", "במיא", "מישתלח", "משכאי", "וקיימתי", "בעצמי", "(קהלת", "ז,", "יב)", "החכמה", "תחיה", "בעליה"]

abbrev skinSheds (shekels : Nat) (emptyStomach : Bool) : Bool := decide (shekels ≥ 3) && emptyStomach
abbrev endangered (shekels : Nat) (satInWater : Bool) : Bool := decide (shekels ≥ 1) && !satInWater

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "האי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 13).take 4 = ["אמר", "ר'", "אבהו", "בדידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 5 = ["תלתא", "תקלי", "חלתית", "אליבא", "ריקנא"]) ∧
    (skinSheds 3 true = true ∧ skinSheds 3 false = false ∧ skinSheds 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 19).take 4 = ["ואכלי", "חד", "תקלא", "חלתיתא"]) ∧
    (endangered 1 false = true ∧ endangered 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsafoetidaOnAnEmptyStomach
