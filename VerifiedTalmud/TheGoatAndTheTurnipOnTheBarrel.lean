import VerifiedTalmud.Catalog
/-! 20a:1–2. The flags mark that eating turnips is its way and that climbing to reach them is too. Since it is a goat’s way to eat turnips, climbing to them is also its way, so the broken barrel counts as eating. The flags mark the public domain and eating from the other animal’s back. The back counts as the injured party’s courtyard, so the owner is liable. -/
namespace Talmud.TheGoatAndTheTurnipOnTheBarrel
open Catalog

def paragraph1 : List String := ["ההוא", "ברחא", "דחזא", "ליפתא", "אפומא", "דדנא", "סריך", "סליק", "אכלה", "לליפתא", "ותבריה", "לדנא", "חייביה", "רבא", "אליפתא", "ואדנא", "נזק", "שלם", "מאי", "טעמא", "כיון", "דאורחיה", "למיכל", "ליפתא", "אורחיה", "נמי", "לסרוכי", "ולמסלק"]
def paragraph2 : List String := ["אמר", "אילפא", "בהמה", "ברשות", "הרבים", "ופשטה", "צוארה", "ואכלה", "מעל", "גבי", "חברתה", "חייבת", "מאי", "טעמא", "גבי", "חברתה", "כחצר", "הניזק", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev fullForBarrel (eatsTurnips climbs : Bool) : Bool := eatsTurnips && climbs
abbrev liableForEating (publicDomain fromOthersBack : Bool) : Bool := !publicDomain || fromOthersBack

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  if p = «ilfa» then decide ((words.drop 29).take 1 = ["אילפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 20).take 8 = ["כיון", "דאורחיה", "למיכל", "ליפתא", "אורחיה", "נמי", "לסרוכי", "ולמסלק"]) ∧
    (fullForBarrel true true = true ∧ fullForBarrel false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 42).take 5 = ["גבי", "חברתה", "כחצר", "הניזק", "דמי"]) ∧
    (liableForEating true true = true ∧ liableForEating true false = false ∧ liableForEating false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheGoatAndTheTurnipOnTheBarrel
