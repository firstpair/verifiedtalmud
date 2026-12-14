import VerifiedTalmud.Catalog
/-! 12a:14–15. Code certain betrothal as two, doubtful as one and none as zero. The flag records that the object is worth a peruta here. Rav Ḥisda does not allow for a doubt when the object is worth less than a peruta. -/
namespace Talmud.DoubtfulBetrothalValue
open Catalog

def paragraph14 : List String := ["ההוא", "גברא", "דאקדיש", "בזוודא", "דאורדי", "יתיב", "רב", "שימי", "בר", "חייא", "קמיה", "דרב", "וקא", "מעיין", "בה", "אי", "אית", "בה", "שוה", "פרוטה", "אין", "אי", "לא", "לא", "ואי", "לית", "בה", "שוה", "פרוטה", "לא", "והאמר", "שמואל", "חיישינן", "לא", "קשיא", "הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]
def paragraph15 : List String := ["ההוא", "גברא", "דאקדיש", "באבנא", "דכוחלא", "יתיב", "רב", "חסדא", "וקא", "משער", "ליה", "אי", "אית", "ביה", "שוה", "פרוטה", "אין", "ואי", "לא", "לא", "ואי", "לית", "ביה", "שוה", "פרוטה", "לא", "והא", "אמר", "שמואל", "חיישינן", "רב", "חסדא", "לא", "סבר", "ליה", "דשמואל"]

def words : List String := paragraph14 ++ paragraph15
abbrev shmuelStatus (worthPeruta : Bool) : Nat := if worthPeruta then 2 else 1
abbrev hisdaStatus (worthPeruta : Bool) : Nat := if worthPeruta then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 2 = ["קמיה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 48).take 1 = ["חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 35).take 6 = ["הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]) ∧
    (shmuelStatus w = 2 ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 71).take 6 = ["רב", "חסדא", "לא", "סבר", "ליה", "דשמואל"]) ∧
    (hisdaStatus w ≠ shmuelStatus w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DoubtfulBetrothalValue
