import VerifiedTalmud.Catalog
/-! 48a:6–8. The flags say she entered with permission and that the owner’s animal was harmed by her property. The goat ate her dough and died, and Rava held her liable. In Rav’s case the produce was brought in without permission, so its owner did not take on guarding it and is exempt: the animal should not have eaten. Here she came with permission and took on the guarding. -/
namespace Talmud.TheGoatThatAteTheDough
open Catalog

def paragraph6 : List String := ["ההיא", "איתתא", "דעלתה", "למיפא", "בההוא", "ביתא", "אתא", "ברחא", "דמרי", "דביתא", "אכלה", "ללישא", "חביל", "ומית", "חייבה", "רבא", "לשלומי", "דמי", "ברחא"]
def paragraph7 : List String := ["לימא", "פליגא", "אדרב", "דאמר", "רב", "הויא", "לה", "שלא", "תאכל"]
def paragraph8 : List String := ["אמרי", "הכי", "השתא", "התם", "שלא", "ברשות", "לא", "קביל", "עליה", "נטירותא", "הכא", "ברשות", "קביל", "עליה", "נטירותא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mustPay (withPermission animalHarmed : Bool) : Bool := withPermission && animalHarmed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 3 = ["חייבה", "רבא", "לשלומי"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["דאמר", "רב", "הויא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 5 = ["חייבה", "רבא", "לשלומי", "דמי", "ברחא"]) ∧
    (mustPay true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 7 = ["התם", "שלא", "ברשות", "לא", "קביל", "עליה", "נטירותא"]) ∧
    (mustPay false true = false ∧ mustPay true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGoatThatAteTheDough
