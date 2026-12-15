import VerifiedTalmud.Catalog
/-! 14a:6–8. Counting a primary source as degree 0, food touching a source of degree d has degree d + 1. Flesh made impure by an offspring of impurity is second; burned with flesh made impure by a primary source (first degree) it stays second, so nothing is added. Rav Yehuda: the flesh touched an offspring of an offspring, so it is third, and he holds that third-degree food may be made second by burning it with first-degree food. -/
namespace Talmud.ThirdDegreeBurnedWithSecond
open Catalog

def paragraph6 : List String := ["גמ׳", "מכדי", "בשר", "שנטמא", "בוולד", "הטומאה", "מאי", "הוי", "שני", "כי", "שריף", "ליה", "בהדי", "בשר", "שנטמא", "באב", "הטומאה", "מאי", "הוי", "שני", "שני"]
def paragraph7 : List String := ["ושני", "הוא", "מאי", "מוסיף", "לו", "טומאה", "על", "טומאתו", "איכא"]
def paragraph8 : List String := ["אמר", "רב", "יהודה", "הכא", "בוולד", "וולד", "עסקינן", "דהוי", "ליה", "שלישי", "וקסבר", "שלישי", "מותר", "לעשותו", "שני"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev touched (d : Nat) : Nat := d + 1
abbrev burnedWith (own other : Nat) : Nat := min own (touched other)
abbrev raised (p : Person) : Bool := decide (p = «rav-yehudah-b-yechezkel») && decide (burnedWith (touched 2) (touched 0) < touched 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 6 = ["מאי", "הוי", "שני", "כי", "שריף", "ליה"]) ∧
    (burnedWith (touched 1) (touched 0) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 37).take 8 = ["דהוי", "ליה", "שלישי", "וקסבר", "שלישי", "מותר", "לעשותו", "שני"]) ∧
    (raised «rav-yehudah-b-yechezkel» = true ∧ burnedWith (touched 2) (touched 0) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdDegreeBurnedWithSecond
