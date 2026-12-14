import VerifiedTalmud.Catalog
/-! 26b:5–6. The flags mark sleeping by day and a young man. Rabbi Natan allows it by day and forbids it at night; Rabbi Yosei makes young men always remove them. The flags mark wives present and young men. Abaye limits the concern to young men whose wives are with them, not to emission as such. -/
namespace Talmud.SleepingInPhylacteries
open Catalog

def paragraph5 : List String := ["ת\"ר", "הנכנס", "לישן", "ביום", "רצה", "חולץ", "רצה", "מניח", "בלילה", "חולץ", "ואינו", "מניח", "דברי", "רבי", "נתן", "רבי", "יוסי", "אומר", "הילדים", "לעולם", "חולצין", "ואינן", "מניחין", "מפני", "שרגילין", "בטומאה"]
def paragraph6 : List String := ["לימא", "קסבר", "רבי", "יוסי", "בעל", "קרי", "אסור", "להניח", "תפילין", "אמר", "אביי", "בילדים", "ונשותיהן", "עמהן", "עסקינן", "שמא", "יבואו", "לידי", "הרגל", "דבר"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayLeave (byDay youngMan : Bool) := byDay && !youngMan
abbrev concern (wivesPresent youngMan : Bool) := wivesPresent && youngMan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "נתן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «abaye» then decide ((words.drop 35).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["בלילה", "חולץ", "ואינו", "מניח", "דברי", "רבי", "נתן"]) ∧
    (mayLeave false y = false ∧ (mayLeave true y = true ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w y : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 4 = ["בילדים", "ונשותיהן", "עמהן", "עסקינן"]) ∧
    (concern w y = true ↔ w = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases y <;> decide

end Talmud.SleepingInPhylacteries
