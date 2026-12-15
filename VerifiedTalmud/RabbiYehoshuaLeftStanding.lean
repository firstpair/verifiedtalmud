import VerifiedTalmud.Catalog
/-! 36a:16. The first flag says Rabban Gamliel was still lecturing, the second that he invited Rabbi Yehoshua to sit. He was not invited, so he stood as long as the lecture went on. ר״ג in this story of the deposition is Rabban Gamliel of Yavne. The first flag says the people protested, the second that the Nasi wanted the interpreter to continue. Once the people told Ḥutzpit the interpreter to stop, he stopped whatever the Nasi wanted. -/
namespace Talmud.RabbiYehoshuaLeftStanding
open Catalog

def words : List String := ["והיה", "ר\"ג", "עומד", "ודורש", "ור'", "יהושע", "עומד", "על", "רגליו", "עד", "שריננו", "כל", "העם", "ואמרו", "לחוצפית", "המתורגמן", "עמוד", "ועמד:"]

abbrev keepsStanding (lecturing invited : Bool) : Bool := lecturing && !invited
abbrev interpreterGoesOn (protest nasiWants : Bool) : Bool := nasiWants && !protest

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["ר\"ג"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["יהושע", "עומד"]) else
  if p = «chutspit-the-translator» then decide ((words.drop 14).take 1 = ["לחוצפית"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «chutspit-the-translator» = true ∧
     (words.drop 4).take 5 = ["ור'", "יהושע", "עומד", "על", "רגליו"]) ∧
    (keepsStanding true i = !i ∧ keepsStanding false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «chutspit-the-translator» = true ∧
     (words.drop 13).take 4 = ["ואמרו", "לחוצפית", "המתורגמן", "עמוד"]) ∧
    (interpreterGoesOn true n = false ∧ interpreterGoesOn false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RabbiYehoshuaLeftStanding
