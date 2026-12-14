import VerifiedTalmud.Catalog
/-! 58b:4–6. The first flag marks wine mixed with water by a gentile, the second the fence “go around, nazirite, do not approach the vineyard”. Such wine is forbidden because of the fence; wine a gentile did not handle is permitted. The same flags. He saw a Jew drink wine that a gentile had mixed and forbade it for the same reason. -/
namespace Talmud.WineMixedByAGentile
open Catalog

def paragraph4 : List String := ["בעא", "מיניה", "ר'", "אסי", "מר'", "יוחנן", "יין", "שמסכו", "עובד", "כוכבים", "מהו", "א\"ל", "ואימא", "מזגו", "א\"ל", "אנא", "כדכתיב", "קאמינא", "(משלי", "ט,", "ב)", "טבחה", "טבחה", "מסכה", "יינה", "א\"ל", "לשון", "תורה", "לעצמה", "לשון", "חכמים", "לעצמו"]
def paragraph5 : List String := ["מאי", "א\"ל", "אסור", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]
def paragraph6 : List String := ["רבי", "ירמיה", "איקלע", "לסבתא", "חזא", "חמרא", "דמזגי", "עובד", "כוכבים", "ואישתי", "ישראל", "מיניה", "ואסר", "להו", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב", "אתמר", "נמי", "א\"ר", "יוחנן", "ואמרי", "לה", "א\"ר", "אסי", "א\"ר", "יוחנן", "יין", "שמזגו", "עובד", "כוכבים", "אסור", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayDrink (gentileMixed fenceApplies : Bool) := !gentileMixed || !fenceApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 4 = ["ר'", "אסי", "מר'", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["מר'", "יוחנן", "יין"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 45).take 3 = ["רבי", "ירמיה", "איקלע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 40).take 5 = ["סחור", "סחור", "לכרמא", "לא", "תקרב"]) ∧
    (mayDrink false f = true ∧ mayDrink true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 57).take 7 = ["ואסר", "להו", "משום", "לך", "לך", "אמרין", "נזירא"]) ∧
    (mayDrink true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WineMixedByAGentile
