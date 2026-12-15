import VerifiedTalmud.Catalog
/-! 51a:18. The flags mark that the traveller said “my residence is in my place” and that he named a tree or landmark instead. Rav Naḥman sets the dispute only in the first case. The flags mark that the eiruv is made with bread and that it establishes a residence. For Rabbi Meir (ר״מ) an eiruv proper is a residence established with bread; a residence without bread is not his eiruv. -/
namespace Talmud.MeirsEiruvOfBread
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "מחלוקת", "במקומי", "דר\"מ", "סבר", "עיקר", "עירוב", "בפת"]

abbrev disputeApplies (saysMyPlace atTree : Bool) : Bool := saysMyPlace && !atTree
abbrev eiruvByMeir (bread residence : Bool) : Bool := bread && residence

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["דר\"מ"]) else
  false

theorem textualCase (m t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 2 = ["מחלוקת", "במקומי"]) ∧
    (disputeApplies m t = true ↔ m = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (b r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["סבר", "עיקר", "עירוב", "בפת"]) ∧
    (eiruvByMeir b r = true ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.MeirsEiruvOfBread
