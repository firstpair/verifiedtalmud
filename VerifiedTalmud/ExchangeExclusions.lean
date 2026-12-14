import VerifiedTalmud.Catalog
/-! 47b:1–2. Code a coin as one and items forbidden for benefit as two. The second view is reported for Rav Zevid or, alternatively, Rav Ashi. The second version keeps the same pair of exclusions and adds that no verse is needed for the other case. -/
namespace Talmud.ExchangeExclusions
open Catalog

def paragraph1 : List String := ["במרוקא", "למקניא", "לאפוקי", "מדלוי", "דאמר", "בכליו", "של", "מקנה", "קמ\"ל", "למקניא", "ולא", "לקנויי", "ביה", "רב", "פפא", "אמר", "למעוטי", "מטבע", "ורב", "זביד", "ואיתימא", "רב", "אשי", "אמר", "למעוטי", "איסורי", "הנאה"]
def paragraph2 : List String := ["איכא", "דאמרי", "ביה", "אמר", "רב", "פפא", "למעוטי", "מטבע", "דכשר", "אמר", "רב", "זביד", "ואיתימא", "רב", "אשי", "למעוטי", "איסורי", "הנאה", "אבל", "מוריקא", "לא", "אצטריך:"]

def words : List String := paragraph1 ++ paragraph2
abbrev excludes (p : Person) : Nat := if p = «rav-pappa» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 1 = ["פפא"]) else
  if p = «rav-zevid» then decide ((words.drop 19).take 1 = ["זביד"]) else
  if p = «rav-ashi» then decide ((words.drop 22).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 5 = ["רב", "פפא", "אמר", "למעוטי", "מטבע"]) ∧
    (excludes «rav-pappa» = 1 ∧ excludes «rav-zevid» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 9 = ["אמר", "רב", "זביד", "ואיתימא", "רב", "אשי", "למעוטי", "איסורי", "הנאה"] ∧
     (words.drop 45).take 4 = ["אבל", "מוריקא", "לא", "אצטריך:"]) ∧
    (excludes «rav-pappa» ≠ excludes «rav-zevid») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeExclusions
