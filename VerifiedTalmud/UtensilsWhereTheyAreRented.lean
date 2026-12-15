import VerifiedTalmud.Catalog
/-! 33a:6–7. The first flag marks a utensil used to prepare food, the second a place where such items are rented. An item not used for food is forbidden where such items are rented. The flags are as above. By inference a food utensil is forbidden even where it is not rented; that is Rabbi Eliezer, taken to be Rabbi Eliezer ben Hyrcanus. Rav Adda bar Ahava, who says so, is left unnamed (two identical catalog entries). -/
namespace Talmud.UtensilsWhereTheyAreRented
open Catalog

def paragraph6 : List String := ["מתני׳", "וכל", "דבר", "שאין", "עושין", "בו", "אוכל", "נפש", "מקום", "שמשכירין", "כיוצא", "בהן", "אסור"]
def paragraph7 : List String := ["גמ׳", "מכלל", "דרישא", "אף", "על", "פי", "שאין", "משכירין", "מאן", "תנא", "אמר", "רב", "אדא", "בר", "אהבה", "רבי", "אליעזר", "היא"]

def words : List String := paragraph6 ++ paragraph7
abbrev borrowForbidden (foodUtensil rentedHere : Bool) : Bool := foodUtensil || rentedHere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 3 = ["רבי", "אליעזר", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 12 = ["וכל", "דבר", "שאין", "עושין", "בו", "אוכל", "נפש", "מקום", "שמשכירין", "כיוצא", "בהן", "אסור"]) ∧
    (borrowForbidden false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 7 = ["מכלל", "דרישא", "אף", "על", "פי", "שאין", "משכירין"]) ∧
    (borrowForbidden true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UtensilsWhereTheyAreRented
