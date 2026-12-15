import VerifiedTalmud.Catalog
/-! 4:11:3. The flags mark that the pregnancy ended in birth and that it ended in a miscarriage. Rebbi Yudan asks whether the matter lasts until she gives birth; the answer counts either ending. The flags mark that only a birth was thought to end the matter and that a miscarriage counts. The answer “no, even if she miscarried” rejects the reading that only birth counts. -/
namespace Talmud.WaitingEndsWithBirthOrMiscarriage
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "בָּעֵי.", "סוֹף", "דָּבָר", "עַד", "שֶׁתֵּלֵד.", "לֹא", "אֲפִילוּ", "הִפִּילָה."]

abbrev waitingEnds (gaveBirth miscarried : Bool) : Bool := gaveBirth || miscarried
abbrev askedOnlyBirth (birthOnly miscarriageCounts : Bool) : Bool := birthOnly && !miscarriageCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 3).take 4 = ["סוֹף", "דָּבָר", "עַד", "שֶׁתֵּלֵד."]) ∧
    (waitingEnds b m = true ↔ b = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 7).take 3 = ["לֹא", "אֲפִילוּ", "הִפִּילָה."]) ∧
    (askedOnlyBirth b m = true ↔ b = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.WaitingEndsWithBirthOrMiscarriage
