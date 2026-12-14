import VerifiedTalmud.Catalog
/-! 79b:2–3. The flags mark a thief and an ox. He pays fivefold for an ox and fourfold for a sheep; Rav Ḥisda adds that he drove the animal with a stick. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. The flags mark being seen and hiding. He hid from them, so he is a thief despite being seen; one seen and not hiding is a robber. -/
namespace Talmud.ThiefHiddenInTheWoods
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "אלעזר", "ראוהו", "שהטמין", "בחורשין", "וטבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "אמאי", "הא", "לא", "משך", "א\"ר", "חסדא", "שהכישה", "במקל"]
def paragraph3 : List String := ["אמרי", "וכיון", "דראוהו", "גזלן", "הוא", "כיון", "דקא", "מטמרי", "מנייהו", "גנב", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev payment (thief ox : Bool) : Nat := if !thief then 0 else if ox then 5 else 4
abbrev isThief (seen hides : Bool) : Bool := hides || !seen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["א\"ר", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (payment true true = 5 ∧ payment true false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 6 = ["כיון", "דקא", "מטמרי", "מנייהו", "גנב", "הוא"]) ∧
    (isThief true true = true ∧ isThief true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThiefHiddenInTheWoods
