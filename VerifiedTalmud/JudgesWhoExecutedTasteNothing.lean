import VerifiedTalmud.Catalog
/-! 14b:12–13. The flag says they meet only to examine the case; Abaye suggests that. The first flag says they executed someone that day, the second that they are a Sanhedrin; Rabbi Akiva (ר"ע) derives it from “you shall not eat over the blood”. -/
namespace Talmud.JudgesWhoExecutedTasteNothing
open Catalog

def paragraph12 : List String := ["א\"ל", "אביי", "ודלמא", "לעיוני", "בדיניה", "דאי", "לא", "תימא", "הכי", "דיני", "נפשות", "דקתני", "ה\"נ", "דקטלין", "ליה"]
def paragraph13 : List String := ["והא", "קא", "מימנעי", "משמחת", "יום", "טוב", "דתניא", "ר\"ע", "אומר", "מנין", "לסנהדרין", "(שראו", "בא')", "שהרגו", "את", "הנפש", "שאין", "טועמין", "כל", "אותו", "היום", "ת\"ל", "(ויקרא", "יט,", "כו)", "לא", "תאכלו", "על", "הדם"]

def words : List String := paragraph12 ++ paragraph13
abbrev fastsThatDay (executed sanhedrin : Bool) : Bool := executed && sanhedrin
abbrev objector (p : Person) (examineFirst : Bool) : Bool := decide (p = «abaye») && examineFirst

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 22).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 3 = ["ודלמא", "לעיוני", "בדיניה"]) ∧
    (objector «abaye» b = b ∧ objector «rabbi-akiva» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 5 = ["שאין", "טועמין", "כל", "אותו", "היום"]) ∧
    (fastsThatDay a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JudgesWhoExecutedTasteNothing
