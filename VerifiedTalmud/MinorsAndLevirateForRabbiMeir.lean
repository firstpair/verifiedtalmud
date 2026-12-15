import VerifiedTalmud.Catalog
/-! 32a:1. The flags mark that the boy and that the girl are adults. Rabbi Meir rules that a minor boy and a minor girl neither perform ḥaliṣa nor enter levirate marriage, so both must be adults. The flags mark that the boy and the girl are adults. Levirate marriage, like ḥaliṣa, is excluded if either is a minor; the Gemara ascribes the ruling to Rabbi Meir, who is concerned with the minority. -/
namespace Talmud.MinorsAndLevirateForRabbiMeir
open Catalog

def words : List String := ["ר\"מ", "היא", "דתניא", "קטן", "וקטנה", "לא", "חולצין", "ולא", "מיבמין", "דברי", "ר\"מ"]

abbrev levirateValid (boyAdult girlAdult : Bool) : Bool := boyAdult && girlAdult
abbrev halitzaValid (boyAdult girlAdult : Bool) : Bool := boyAdult && girlAdult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["קטן", "וקטנה", "לא", "חולצין", "ולא", "מיבמין"]) ∧
    (halitzaValid b g = true ↔ b = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (b g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 2 = ["דברי", "ר\"מ"]) ∧
    (levirateValid b g = false ↔ b = false ∨ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.MinorsAndLevirateForRabbiMeir
