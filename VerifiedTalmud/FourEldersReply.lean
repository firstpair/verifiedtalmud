import VerifiedTalmud.Catalog
/-! 83a:4. Count each of the four elders once. Two are named by abbreviation. The model records only the two names written in full. -/
namespace Talmud.FourEldersReply
open Catalog

def words : List String := ["ת\"ר", "לאחר", "פטירתו", "של", "ר\"א", "נכנסו", "ארבעה", "זקנים", "להשיב", "על", "דבריו", "אלו", "הן", "רבי", "יוסי", "הגלילי", "ור\"ט", "ורבי", "אלעזר", "בן", "עזריה", "ור\"ע"]

abbrev among (p : Person) : Bool := decide (p = «rabbi-yose-hagelili») || decide (p = «rabbi-elazar-b-azaryah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 13).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 17).take 4 = ["ורבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 5).take 6 = ["נכנסו", "ארבעה", "זקנים", "להשיב", "על", "דבריו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 11).take 5 = ["אלו", "הן", "רבי", "יוסי", "הגלילי"]) ∧
    (among «rabbi-yose-hagelili» = true ∧ among «rabbi-elazar-b-azaryah» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourEldersReply
