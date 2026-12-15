import VerifiedTalmud.Catalog
/-! 60b:6. The flags mark Rabbi Neḥemya’s view and the remainders of blood. He taught that the remainders are indispensable. The flags mark the report that the remainders are not indispensable and the report that they are. Rabbi Yoḥanan is quoted both ways, which is the difficulty. -/
namespace Talmud.NehemyaAndTheRemaindersOfBlood
open Catalog

def words : List String := ["ומי", "אמר", "ר'", "יוחנן", "הכי", "והאמר", "רבי", "יוחנן", "תנא", "ר'", "נחמיה", "כדברי", "האומר", "שירים", "מעכבי", "קשיא"]

abbrev indispensable (nehemyaView remainders : Bool) : Bool := nehemyaView && remainders
abbrev contradiction (saidNotIndispensable saidIndispensable : Bool) : Bool := saidNotIndispensable && saidIndispensable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 10).take 1 = ["נחמיה"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 11).take 4 = ["כדברי", "האומר", "שירים", "מעכבי"]) ∧
    (indispensable n r = true ↔ n = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 5 = ["ומי", "אמר", "ר'", "יוחנן", "הכי"]) ∧
    (contradiction a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NehemyaAndTheRemaindersOfBlood
