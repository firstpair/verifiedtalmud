import VerifiedTalmud.Catalog
/-! 20a:12–13. The first flag marks that Hillel said the animal was a female peace offering, the second that it was a Festival. Burnt offerings are male, so once he called it a peace offering they let him pass, Festival or not. Ruling 1 follows Beit Hillel, ruling 0 Beit Shammai. The first flag marks Beit Shammai’s upper hand that day, the second Bava ben Buta’s knowledge. A disciple of Shammai the Elder who knew the halakha followed Beit Hillel, so the ruling stays with them. -/
namespace Talmud.HillelSwungTheTail
open Catalog

def paragraph12 : List String := ["ת\"ר", "מעשה", "בהלל", "הזקן", "שהביא", "עולתו", "לעזרה", "לסמוך", "עליה", "ביו\"ט", "חברו", "עליו", "תלמידי", "שמאי", "הזקן", "אמרו", "לו", "מה", "טיבה", "של", "בהמה", "זו", "אמר", "להם", "נקבה", "היא", "ולזבחי", "שלמים", "הבאתיה", "כשכש", "להם", "בזנבה", "והלכו", "להם"]
def paragraph13 : List String := ["ואותו", "היום", "גברה", "ידם", "של", "בית", "שמאי", "על", "בית", "הלל", "ובקשו", "לקבוע", "הלכה", "כמותן", "והיה", "שם", "זקן", "אחד", "מתלמידי", "שמאי", "הזקן", "ובבא", "בן", "בוטא", "שמו", "שהיה", "יודע", "שהלכה", "כבית", "הלל", "ושלח"]

def words : List String := paragraph12 ++ paragraph13
abbrev allowedPast (claimedPeace festival : Bool) : Bool := claimedPeace || !festival
abbrev ruling (upperHand knowsTruth : Bool) : Nat := if knowsTruth then 1 else if upperHand then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 2).take 2 = ["בהלל", "הזקן"]) else
  if p = «shammai» then decide ((words.drop 13).take 2 = ["שמאי", "הזקן"]) else
  if p = «bava-b-buta» then decide ((words.drop 55).take 3 = ["ובבא", "בן", "בוטא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 24).take 5 = ["נקבה", "היא", "ולזבחי", "שלמים", "הבאתיה"]) ∧
    (allowedPast true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (u : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 59).take 5 = ["שהיה", "יודע", "שהלכה", "כבית", "הלל"]) ∧
    (ruling u true = 1) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HillelSwungTheTail
