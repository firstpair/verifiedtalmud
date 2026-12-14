import VerifiedTalmud.Catalog
/-! 99b:7–8. The first flag marks the inference from the mishna, the second that Shmuel retracted. Shmuel inferred that one must pay rent; Rabbi Yoḥanan said he retracted. The first flag marks consecrated property, the second knowing use. Consecrated property used unknowingly is like an ordinary person’s used knowingly. -/
namespace Talmud.ShmuelRetractedOnRent
open Catalog

def paragraph7 : List String := ["ויתיב", "ר'", "אבהו", "קמיה", "דרבי", "יוחנן", "ויתיב", "וקאמר", "משמיה", "דשמואל", "זאת", "אומרת", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "(א\"ל", "רבי", "יוחנן)", "הדר", "ביה", "שמואל", "מההיא"]
def paragraph8 : List String := ["וממאי", "דמההיא", "הדר", "ביה", "דלמא", "מהא", "הדר", "לא", "מההיא", "הדר", "ביה", "כדרבא", "דאמר", "רבא", "הקדש", "שלא", "מדעת", "כהדיוט", "מדעת", "דמי"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustPayRent (fromMishna retracted : Bool) : Bool := fromMishna && !retracted
abbrev liable (consecrated knowing : Bool) : Bool := consecrated || knowing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["אבהו", "קמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["דרבי", "יוחנן", "ויתיב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["משמיה", "דשמואל"]) else
  if p = «rava» then decide ((words.drop 40).take 3 = ["דאמר", "רבא", "הקדש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 9 = ["הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (mustPayRent true r = !r ∧ mustPayRent false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 6 = ["הקדש", "שלא", "מדעת", "כהדיוט", "מדעת", "דמי"]) ∧
    (liable true false = liable false true ∧ (liable c k = false ↔ c = false ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

end Talmud.ShmuelRetractedOnRent
