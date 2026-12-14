import VerifiedTalmud.Catalog
/-! 20b:17–18. The first flag marks the inference he drew, the second a loss to the owner. On that inference rent is owed even without loss. The first flag marks silence, the second attention to what was said. He did not attend to it, so his silence was no agreement. -/
namespace Talmud.SilenceIsNotAgreement
open Catalog

def paragraph17 : List String := ["ויתיב", "רבי", "אבהו", "קמיה", "דר'", "יוחנן", "וקאמר", "משמיה", "דשמואל", "זאת", "אומרת", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "ושתק", "ליה"]
def paragraph18 : List String := ["איהו", "סבר", "מדשתיק", "מודה", "ליה", "ולא", "היא", "אשגוחי", "לא", "אשגח", "ביה"]

def words : List String := paragraph17 ++ paragraph18
abbrev owesRent (shmuelInference ownerLoses : Bool) : Bool := shmuelInference || ownerLoses
abbrev agreed (silent attended : Bool) : Bool := silent && attended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["דר'", "יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["דשמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 9 = ["הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (owesRent true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 4 = ["אשגוחי", "לא", "אשגח", "ביה"]) ∧
    (agreed true false = false ∧ agreed s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilenceIsNotAgreement
