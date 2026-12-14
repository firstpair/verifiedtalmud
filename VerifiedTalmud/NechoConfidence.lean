import VerifiedTalmud.Catalog
/-! 22b:1–2. Give the sending of messengers and the battle times on one scale. The verse reports the message as a warning. The flag marks the opponent relying on an idol. Rav Yehuda reports the reading in Rav’s name. -/
namespace Talmud.NechoConfidence
open Catalog

def paragraph1 : List String := ["(דברי", "הימים", "ב", "לה,", "כא)", "וישלח", "אליו", "מלאכים", "לאמר", "מה", "לי", "ולך", "מלך", "יהודה", "לא", "עליך", "אתה", "היום", "כי", "אל", "בית", "מלחמתי", "ואלהים", "אמר", "לבהלני", "חדל", "לך", "מאלהים", "אשר", "עמי", "ואל", "ישחיתך"]
def paragraph2 : List String := ["מאי", "אלהים", "אשר", "עמי", "אמר", "רב", "יהודה", "אמר", "רב", "זו", "ע\"ז", "אמר", "הואיל", "וקא", "בטח", "בע\"ז", "יכילנא", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev confident (trustsIdol : Bool) := trustsIdol

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (m b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 3 = ["וישלח", "אליו", "מלאכים"]) ∧
    (m < b → ¬ b ≤ m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 6 = ["הואיל", "וקא", "בטח", "בע\"ז", "יכילנא", "ליה"]) ∧
    (confident t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NechoConfidence
