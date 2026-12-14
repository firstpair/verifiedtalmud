import VerifiedTalmud.Catalog
/-! 34a:5–7. The carcass of a kosher bird does not defile outside, yet whoever eats it defiles garments while it is in the throat. The flags record a kosher bird’s carcass and that it is in the eater’s throat. Food defiles at an egg’s bulk, while the eater is defiled only once he eats half a peras. Half a peras is taken here as two eggs, which is a modelling assumption. -/
namespace Talmud.EaterAndFoodWhichIsStricter
open Catalog

def paragraph5 : List String := ["מאן", "חבריא", "רבה", "בר", "בר", "חנה", "היא", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מאי", "אהדרי", "רבי", "אליעזר", "ורבי", "יהושע", "להדדי"]
def paragraph6 : List String := ["אמר", "לו", "ר\"א", "לרבי", "יהושע", "מצינו", "אוכל", "חמור", "מן", "האוכל", "דאילו", "נבלת", "עוף", "טהור", "בחוץ", "לא", "מטמא", "ואילו", "אוכלה", "מטמא", "בגדים", "אבית", "הבליעה", "ואנו", "היאך", "לא", "נעשה", "אוכל", "כמאכל"]
def paragraph7 : List String := ["ורבי", "יהושע", "מנבלת", "עוף", "טהור", "לא", "גמרינן", "דחידוש", "הוא", "אלא", "מצינו", "שהמאכל", "חמור", "מן", "האוכל", "דאילו", "מאכל", "בכביצה", "ואוכל", "עד", "דאכיל", "כחצי", "פרס", "ואנו", "היאך", "נעשה", "אוכל", "כמאכל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev eaterStricter (kosherBird inThroat : Bool) := kosherBird && inThroat
abbrev foodDefiles (eggs : Nat) : Bool := decide (1 ≤ eggs)
abbrev eaterDefiled (halfPeras : Nat) (eggs : Nat) : Bool := decide (eggs ≥ halfPeras)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 2).take 5 = ["רבה", "בר", "בר", "חנה", "היא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["א\"ר", "יוחנן", "מאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 5 = ["אמר", "לו", "ר\"א", "לרבי", "יהושע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 50).take 3 = ["ורבי", "יהושע", "מנבלת"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["מצינו", "אוכל", "חמור", "מן", "האוכל"]) ∧
    (eaterStricter true true = true ∧ eaterStricter k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 65).take 8 = ["דאילו", "מאכל", "בכביצה", "ואוכל", "עד", "דאכיל", "כחצי", "פרס"]) ∧
    (foodDefiles 1 = true ∧ eaterDefiled 2 1 = false ∧ eaterDefiled 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EaterAndFoodWhichIsStricter
