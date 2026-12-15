import VerifiedTalmud.Catalog
/-! 3a:5. The numbers stand for the three honors he names: 0 his own, 1 his father’s house, 2 God’s. Only the last was his purpose. The flag says the translation was made, the number counts the disputes in Israel. He translated so that disputes would not multiply: without the translation there would be more. -/
namespace Talmud.NotForMyHonorNorMyFathersHouse
open Catalog

def words : List String := ["עמד", "יונתן", "בן", "עוזיאל", "על", "רגליו", "ואמר", "אני", "הוא", "שגליתי", "סתריך", "לבני", "אדם", "גלוי", "וידוע", "לפניך", "שלא", "לכבודי", "עשיתי", "ולא", "לכבוד", "בית", "אבא", "אלא", "לכבודך", "עשיתי", "שלא", "ירבו", "מחלוקת", "בישראל"]

abbrev forHonorOf (n : Nat) : Bool := n == 2
abbrev disputesAfter (translated : Bool) (d : Nat) : Nat := if translated then d else d + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-uziel» then decide ((words.drop 1).take 3 = ["יונתן", "בן", "עוזיאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 16).take 10 = ["שלא", "לכבודי", "עשיתי", "ולא", "לכבוד", "בית", "אבא", "אלא", "לכבודך", "עשיתי"]) ∧
    (((List.range 3).filter forHonorOf).length = 1 ∧ forHonorOf 2 = true ∧ forHonorOf 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 26).take 4 = ["שלא", "ירבו", "מחלוקת", "בישראל"]) ∧
    (disputesAfter true d < disputesAfter false d) := by
  refine ⟨by decide, ?_⟩
  simp [disputesAfter]

end Talmud.NotForMyHonorNorMyFathersHouse
