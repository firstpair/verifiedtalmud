import VerifiedTalmud.Catalog
/-! 78a:6–7. Item 1 is the saddle and packsaddle. Item 2 stands for the sack, the saddlebag and the women’s seat. Count the sack, the saddlebag and the women’s seat. -/
namespace Talmud.DonkeyAndItsGear
open Catalog

def paragraph6 : List String := ["הוא", "הדין", "דאע\"ג", "דלא", "אמר", "ליה", "חמור", "וכליו", "נמי", "אוכף", "ומרדעת", "מכורין", "והא", "קמ\"ל", "דאע\"ג", "דאמר", "ליה", "חמור", "וכליו", "שק", "ודיסקיא", "וכומני", "לא", "קני"]
def paragraph7 : List String := ["מאי", "כומני", "אמר", "רב", "פפא", "בר", "שמואל", "מרכבתא", "דנשי"]

def words : List String := paragraph6 ++ paragraph7
abbrev sold (item : Nat) (saidWithGear : Bool) : Bool := decide (item = 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 27).take 4 = ["רב", "פפא", "בר", "שמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 19).take 5 = ["שק", "ודיסקיא", "וכומני", "לא", "קני"]) ∧
    (sold 1 g = true ∧ sold 2 g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 24).take 9 = ["מאי", "כומני", "אמר", "רב", "פפא", "בר", "שמואל", "מרכבתא", "דנשי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DonkeyAndItsGear
