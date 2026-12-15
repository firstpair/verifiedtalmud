import VerifiedTalmud.Catalog
/-! 85a:21–22. The first flag says the doctor offered is from far away, the second that the injurer offers to heal him himself. A distant doctor is a blind eye, so he may refuse. The first flag says the victim asks for the money to heal himself, the second that he asks for a fixed sum. The injurer may refuse either: the victim may neglect himself and claim more. -/
namespace Talmud.DistantDoctorAndHealingOneself
open Catalog

def paragraph21 : List String := ["ואי", "אמר", "מייתינא", "לך", "אסיא", "רחיקא", "אמר", "ליה", "אסיא", "רחיקא", "עינא", "עוירא"]
def paragraph22 : List String := ["ואי", "א\"ל", "היאך", "הב", "לי", "לדידי", "ואנא", "מסינא", "נפשאי", "א\"ל", "פשעת", "בנפשך", "ושקלת", "מינאי", "טפי", "ואי", "א\"ל", "קוץ", "לי", "מקץ", "א\"ל", "כל", "שכן", "דפשעת", "בנפשך", "וקרו", "לי", "שור", "המזיק"]

def words : List String := paragraph21 ++ paragraph22
abbrev victimRefuses (distantDoctor injurerHeals : Bool) : Bool := distantDoctor || injurerHeals
abbrev injurerRefuses (cashToVictim fixedSum : Bool) : Bool := cashToVictim || fixedSum

theorem textualCase (h : Bool) :
    ((words.drop 8).take 4 = ["אסיא", "רחיקא", "עינא", "עוירא"]) ∧
    (victimRefuses true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c f : Bool) :
    ((words.drop 22).take 5 = ["פשעת", "בנפשך", "ושקלת", "מינאי", "טפי"]) ∧
    (injurerRefuses true f = true ∧ injurerRefuses c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.DistantDoctorAndHealingOneself
