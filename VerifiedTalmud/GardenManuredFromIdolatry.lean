import VerifiedTalmud.Catalog
/-! 49a:16–19. The first flag is false because a permitted cause shares in the result; the second selects Rabbi Yosei’s view rather than the Rabbis’. The soil is a permitted cause beside the manure. A result of the forbidden cause alone stays forbidden. -/
namespace Talmud.GardenManuredFromIdolatry
open Catalog

def paragraph16 : List String := ["ר'", "יוסי", "לדבריהם", "דרבנן", "אמר", "להו", "לדידי", "זה", "וזה", "גורם", "מותר"]
def paragraph17 : List String := ["לדידכו", "דאמריתו", "זה", "וזה", "גורם", "אסור", "אודו", "לי", "מיהת", "אף", "ירקות", "בימות", "הגשמים"]
def paragraph18 : List String := ["ורבנן", "כדאמר", "רב", "מרי", "בריה", "דרב", "כהנא"]
def paragraph19 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי:", "ההוא", "גינתא", "דאיזדבל", "בזבלא", "דעבודת", "כוכבים", "שלח", "רב", "עמרם", "קמיה", "דרב", "יוסף", "א\"ל", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev permitted (forbiddenCauseAlone yoseView : Bool) := !forbiddenCauseAlone && yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 2 = ["כרבי", "יוסי:"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 1 = ["שמואל"]) else
  if p = «rav-amram» then decide ((words.drop 46).take 2 = ["רב", "עמרם"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 49).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 5 = ["לדידי", "זה", "וזה", "גורם", "מותר"]) ∧
    (permitted false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 6 = ["שלח", "רב", "עמרם", "קמיה", "דרב", "יוסף"]) ∧
    (permitted false true = true ∧ permitted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GardenManuredFromIdolatry
