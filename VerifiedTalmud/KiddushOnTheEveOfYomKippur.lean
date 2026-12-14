import VerifiedTalmud.Catalog
/-! 40b:14–15. The first flag marks early kiddush, the second an explicit verbal acceptance. Rav answered Rav Yirmeya bar Abba that he had accepted abstention by the kiddush itself. The first flag marks that the one blessing must taste, the second that a child may drink it. The halakha does not follow Rav Aḥa about the child, so no solution remains. Plain Rav Aḥa is not named, since the catalog has many people of that name. -/
namespace Talmud.KiddushOnTheEveOfYomKippur
open Catalog

def paragraph14 : List String := ["דהאמר", "ליה", "רב", "ירמיה", "בר", "אבא", "לרב", "מי", "בדלת", "וא\"ל", "אין", "בדילנא"]
def paragraph15 : List String := ["לברוך", "עליה", "ולנחיה", "המברך", "צריך", "שיטעום", "ליתביה", "לינוקא", "לית", "הלכתא", "כרב", "אחא", "דילמא", "אתי", "למסרך"]

def words : List String := paragraph14 ++ paragraph15
abbrev abstains (earlyKiddush acceptedByWord : Bool) := earlyKiddush || acceptedByWord
abbrev cupSolution (tasteRequired childMayDrink : Bool) := !tasteRequired || childMayDrink

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 5 = ["רב", "ירמיה", "בר", "אבא", "לרב"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["לרב", "מי", "בדלת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 2 = ["מי", "בדלת"]) ∧
    (abstains true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 3 = ["המברך", "צריך", "שיטעום"]) ∧
    (cupSolution true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KiddushOnTheEveOfYomKippur
