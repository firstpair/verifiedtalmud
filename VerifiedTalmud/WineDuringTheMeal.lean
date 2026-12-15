import VerifiedTalmud.Catalog
/-! 43a:9. The first flag marks wine served during the meal, the second that the diners’ throats are busy eating. During the meal each blesses for himself; after the meal one blesses for all. The flags are as before. The throat is not free during the meal, so the diners cannot wait for one blessing together. -/
namespace Talmud.WineDuringTheMeal
open Catalog

def words : List String := ["בא", "להם", "יין", "בתוך", "המזון:", "שאלו", "את", "בן", "זומא", "מפני", "מה", "אמרו", "בא", "להם", "יין", "בתוך", "המזון", "כל", "אחד", "ואחד", "מברך", "לעצמו", "לאחר", "המזון", "אחד", "מברך", "לכולם", "אמר", "להם", "הואיל", "ואין", "בית", "הבליעה", "פנוי:"]

abbrev eachBlesses (duringMeal throatBusy : Bool) : Bool := duringMeal && throatBusy

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 7).take 2 = ["בן", "זומא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 17).take 5 = ["כל", "אחד", "ואחד", "מברך", "לעצמו"]) ∧
    (eachBlesses d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 29).take 4 = ["הואיל", "ואין", "בית", "הבליעה"]) ∧
    (eachBlesses false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WineDuringTheMeal
