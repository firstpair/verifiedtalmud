import VerifiedTalmud.Catalog
/-! 108b:6–8. The flags mark that we follow Levi and that the act is the cooking rather than the eating. Rav flogs for eating half an olive-bulk of meat with half of milk, not for cooking them; Levi flogs for both. The flags mark that we follow Levi and that the cooking is enough that others would eat the food because of it. Only such cooking makes one liable. Here Levi is the Amora Levi, who disputes Rav and teaches his own baraitot. -/
namespace Talmud.HalfOliveMeatHalfOliveMilk
open Catalog

def paragraph6 : List String := ["גופא", "חצי", "זית", "בשר", "וחצי", "זית", "חלב", "שבשלן", "זה", "עם", "זה", "אמר", "רב", "לוקה", "על", "אכילתו", "ואינו", "לוקה", "על", "בשולו", "מה", "נפשך", "אי", "מצטרפין", "אבשול", "נמי", "לילקי", "אי", "לא", "מצטרפין", "אאכילה", "נמי", "לא", "לילקי"]
def paragraph7 : List String := ["לעולם", "לא", "מצטרפי", "ובבא", "מיורה", "גדולה"]
def paragraph8 : List String := ["ולוי", "אמר", "אף", "לוקה", "על", "בשולו", "וכן", "תני", "לוי", "במתניתין", "כשם", "שלוקה", "על", "אכילתו", "כך", "לוקה", "על", "בשולו", "ובאי", "זה", "בשול", "אמרו", "בבשול", "שאחרים", "אוכלין", "אותו", "מחמת", "בשולו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev flogged (leviView forCooking : Bool) : Bool := !forCooking || leviView
abbrev cookingCounts (leviView edibleThroughCooking : Bool) : Bool := leviView && edibleThroughCooking

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 2 = ["אמר", "רב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 40).take 1 = ["ולוי"]) else
  false

theorem textualCase (l c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 13).take 7 = ["לוקה", "על", "אכילתו", "ואינו", "לוקה", "על", "בשולו"]) ∧
    (flogged l c = false ↔ l = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

theorem consequence (l e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 62).take 6 = ["בבשול", "שאחרים", "אוכלין", "אותו", "מחמת", "בשולו"]) ∧
    (cookingCounts l e = true ↔ l = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.HalfOliveMeatHalfOliveMilk
