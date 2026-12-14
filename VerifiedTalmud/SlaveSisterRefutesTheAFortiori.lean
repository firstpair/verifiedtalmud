import VerifiedTalmud.Catalog
/-! 114b:4–5. The flags say whether the offspring is forbidden with a sibling and with its mother. The inference holds that where offspring with offspring is forbidden, offspring with mother is too; only a case forbidding the first and permitting the second refutes it, and the mule permits the first. A slave born of a maidservant is forbidden to his freed sister but permitted to his mother, the maidservant; this is the shape that refutes the inference. -/
namespace Talmud.SlaveSisterRefutesTheAFortiori
open Catalog

def paragraph4 : List String := ["דהא", "פרד", "בן", "סוסיא", "אחי", "פרדה", "יוכיח", "שמותר", "פרי", "עם", "פרי", "ואסור", "פרי", "עם", "האם"]
def paragraph5 : List String := ["אלא", "אמר", "מר", "בריה", "דרבינא", "משום", "דאיכא", "למימר", "עבד", "בן", "שפחה", "אחי", "משוחררת", "יוכיח", "שאסור", "פרי", "עם", "פרי", "ומותר", "פרי", "עם", "האם"]

def words : List String := paragraph4 ++ paragraph5
abbrev refutes (fruitWithFruitBanned fruitWithMotherBanned : Bool) : Bool := fruitWithFruitBanned && !fruitWithMotherBanned

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 17).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 7).take 8 = ["שמותר", "פרי", "עם", "פרי", "ואסור", "פרי", "עם", "האם"]) ∧
    (refutes false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 23).take 14 = ["עבד", "בן", "שפחה", "אחי", "משוחררת", "יוכיח", "שאסור", "פרי", "עם", "פרי", "ומותר", "פרי", "עם", "האם"]) ∧
    (refutes true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveSisterRefutesTheAFortiori
