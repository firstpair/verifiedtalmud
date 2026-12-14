import VerifiedTalmud.Catalog
/-! 100b:4–5. The first flag marks a claim about land. The second marks that it is joined to a claim about movable property. The flag records the view that a slave is treated like movable property. The attribution to Rabbi Meir is abbreviated in the text and is not modeled. -/
namespace Talmud.OathDrawnByMovables
open Catalog

def paragraph4 : List String := ["קשיא", "ליה", "לרב", "ששת", "זוקקין", "אתא", "לאשמועינן", "תנינא", "זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]
def paragraph5 : List String := ["אלא", "אמר", "רב", "ששת", "הא", "מני", "ר\"מ", "היא", "דאמר", "עבדא", "כמטלטלין", "דמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev oath (isLand joinedToMovables : Bool) := !isLand || joinedToMovables
abbrev slaveOath (slaveLikeMovables : Bool) := oath (!slaveLikeMovables) false

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 12 = ["זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]) ∧
    (oath true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 3 = ["עבדא", "כמטלטלין", "דמי"]) ∧
    (slaveOath s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OathDrawnByMovables
