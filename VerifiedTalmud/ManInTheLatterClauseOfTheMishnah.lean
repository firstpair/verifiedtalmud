import VerifiedTalmud.Catalog
/-! 4a:10–12. The first flag marks the reading of Maveh as man, the second that the latter clause of the mishna already names man. Shmuel argues that this reading would make the latter clause redundant. The first flag marks Rav’s reading of Maveh as man, the second that the latter clause serves to count man among the forewarned. Rav answers that the latter clause comes to count man with the forewarned, so it is not redundant. -/
namespace Talmud.ManInTheLatterClauseOfTheMishnah
open Catalog

def paragraph10 : List String := ["ושמואל", "מ\"ט", "לא", "אמר", "כרב", "אמר", "לך", "אי", "סלקא", "דעתך", "אדם", "הא", "קתני", "סיפא", "שור", "המועד", "ושור", "המזיק", "ברשות", "הניזק", "והאדם"]
def paragraph11 : List String := ["וליתני", "ברישא", "בנזקי", "ממון", "קמיירי", "בנזקי", "גופו", "לא", "קמיירי"]
def paragraph12 : List String := ["ורב", "נמי", "הא", "קתני", "אדם", "בסיפא", "אמר", "לך", "רב", "ההוא", "למחשביה", "בהדי", "מועדין", "הוא", "דאתא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev redundant (mavehIsMan latterClauseHasMan : Bool) := mavehIsMan && latterClauseHasMan
abbrev stillRedundant (mavehIsMan countedWithForewarned : Bool) := mavehIsMan && !countedWithForewarned

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["כרב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["אי", "סלקא", "דעתך", "אדם", "הא", "קתני", "סיפא"]) ∧
    (redundant true true = true ∧ redundant false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 6 = ["ההוא", "למחשביה", "בהדי", "מועדין", "הוא", "דאתא"]) ∧
    (stillRedundant true true = false ∧ stillRedundant true false = true ∧ stillRedundant false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ManInTheLatterClauseOfTheMishnah
