import VerifiedTalmud.Catalog
/-! 75a:11–14. The flags mark that it counts as forbidden fat and that it is excluded from the altar. If it does not count as fat, no verse is needed. It is like an animal that lacks the required time. -/
namespace Talmud.FatOfTheFetus
open Catalog

def paragraph11 : List String := ["איתיביה", "ר'", "יוחנן", "לרבי", "שמעון", "בן", "לקיש", "מה", "חלב", "ושתי", "כליות", "האמורות", "באשם", "מוצא", "מכלל", "שליל", "אף", "כל", "מוצא", "מכלל", "שליל"]
def paragraph12 : List String := ["בשלמא", "לדידי", "היינו", "דאיצטריך", "קרא", "למעוטי", "אלא", "לדידך", "אמאי", "איצטריך", "אמר", "ליה", "טעמא", "דידי", "נמי", "מהכא"]
def paragraph13 : List String := ["ואיכא", "דאמרי", "איתיביה", "רבי", "שמעון", "בן", "לקיש", "לרבי", "יוחנן", "מה", "חלב", "ושתי", "כליות", "האמורות", "באשם", "מוצא", "מכלל", "שליל", "אף", "כל", "מוצא", "מכלל", "שליל"]
def paragraph14 : List String := ["בשלמא", "לדידי", "משום", "הכי", "מיעטיה", "רחמנא", "אלא", "לדידך", "ליקרב", "א\"ל", "מידי", "דהוה", "אמחוסר", "זמן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev verseNeeded (countsAsFat excludedFromAltar : Bool) := countsAsFat && excludedFromAltar
abbrev offered (countsAsFat lackingTime : Bool) := countsAsFat && !lackingTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 5 = ["יוחנן", "לרבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 4 = ["לרבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (f e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 6 = ["בשלמא", "לדידי", "היינו", "דאיצטריך", "קרא", "למעוטי"]) ∧
    (verseNeeded f e = true ↔ (f = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 70).take 4 = ["מידי", "דהוה", "אמחוסר", "זמן"]) ∧
    (offered f l = true ↔ (f = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.FatOfTheFetus
