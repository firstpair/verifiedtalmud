import VerifiedTalmud.Catalog
/-! 84a:7. Treat edibility after cooking the mature ox as sufficient for permission after roasting the young kid. Do not infer a converse. Read the rib ends as a two-word expression and the cartilage as the following token. -/
namespace Talmud.CookingTheOxAndRoastingTheKid
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא", "כל", "הנאכל", "בשור", "הגדול", "בשלקא", "יאכל", "בגדי", "הרך", "בצלי", "ומה", "הן", "ראשי", "כנפים", "והסחוסים", "וגידין", "הרכין", "נידונין", "כבשר"]

abbrev oxTest (cookedOx roastedKid : Bool) := !cookedOx || roastedKid
abbrev examples := (words.drop 14).take 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (o k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרבא"] ∧
     (words.drop 3).take 9 = ["כל", "הנאכל", "בשור", "הגדול", "בשלקא", "יאכל", "בגדי", "הרך", "בצלי"]) ∧
    (oxTest o k = false ↔ o = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["ראשי", "כנפים", "והסחוסים"] ∧
     (words.drop 17).take 4 = ["וגידין", "הרכין", "נידונין", "כבשר"]) ∧
    (examples = ["ראשי","כנפים","והסחוסים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CookingTheOxAndRoastingTheKid
