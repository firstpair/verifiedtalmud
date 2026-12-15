import VerifiedTalmud.Catalog
/-! 15b:14. Read the last words as fixing at slaughter by analogy with thanksgiving loaves. Model the stated analogy with the loaves, assuming all other conditions for piggul. -/
namespace Talmud.FixingLibationsLikeThanksgivingBread
open Catalog

def words : List String := ["אמר", "רבא", "קסבר", "ר\"מ", "הוקבעו", "בשחיטה", "כלחמי", "תודה"]

abbrev fixedHere (slaughtered : Bool) := slaughtered
abbrev affected (slaughtered wrongTime : Bool) := fixedHere slaughtered && wrongTime

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבא", "קסבר", "ר\"מ", "הוקבעו", "בשחיטה", "כלחמי", "תודה"]) ∧
    (words.drop 5 = ["בשחיטה","כלחמי","תודה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 4 = ["הוקבעו", "בשחיטה", "כלחמי", "תודה"]) ∧
    (affected s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.FixingLibationsLikeThanksgivingBread
