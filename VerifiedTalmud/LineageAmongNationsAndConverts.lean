import VerifiedTalmud.Catalog
/-! 78b:2–4. The first flag marks parents who converted. The second marks the father as the more flawed of the two. The Ravina who reports the rule is not linked. The flags mark a male child and an Ammonite father. A daughter is assigned to her Egyptian mother. -/
namespace Talmud.LineageAmongNationsAndConverts
open Catalog

def paragraph2 : List String := ["כי", "אתא", "רבינא", "א\"ר", "יוחנן", "באומות", "הלך", "אחר", "הזכר", "נתגיירו", "הלך", "אחר", "פגום", "שבשניהם", "באומות", "הלך", "אחר", "הזכר", "כדתניא", "מנין", "לאחד", "מן", "האומות", "שבא", "על", "הכנענית", "והוליד", "בן", "שאתה", "רשאי", "לקנותו", "בעבד", "שנאמר", "(ויקרא", "כה,", "מה)", "וגם", "מבני", "התושבים", "הגרים", "עמכם", "מהם", "תקנו"]
def paragraph3 : List String := ["יכול", "אפי'", "אחד", "מן", "הכנענים", "שבא", "על", "אחת", "מן", "האומות", "והוליד", "בן", "שאתה", "רשאי", "לקנותו", "בעבד", "ת\"ל", "אשר", "הולידו", "בארצכם", "מן", "הנולדים", "בארצכם", "ולא", "מן", "הגרים", "בארצכם:"]
def paragraph4 : List String := ["נתגיירו", "הלך", "אחר", "פגום", "שבשניהם:", "במאי", "אילימא", "במצרי", "שנשא", "עמונית", "מאי", "פגום", "שבשניהם", "אית", "בה", "עמוני", "ולא", "עמונית", "אלא", "בעמוני", "שנשא", "מצרית", "אי", "זכר", "הוי", "שדייה", "בתר", "עמוני", "אי", "נקבה", "הוי", "שדייה", "בתר", "מצרית:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev followsFather (converted fatherMoreFlawed : Bool) := !converted || fatherMoreFlawed
abbrev assignedToAmmonite (male ammoniteFather : Bool) := male && ammoniteFather

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["יוחנן", "באומות"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 9 = ["באומות", "הלך", "אחר", "הזכר", "נתגיירו", "הלך", "אחר", "פגום", "שבשניהם"]) ∧
    (followsFather false f = true ∧ (followsFather true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 92).take 12 = ["אי", "זכר", "הוי", "שדייה", "בתר", "עמוני", "אי", "נקבה", "הוי", "שדייה", "בתר", "מצרית:"]) ∧
    (assignedToAmmonite m f = true ↔ (m = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.LineageAmongNationsAndConverts
