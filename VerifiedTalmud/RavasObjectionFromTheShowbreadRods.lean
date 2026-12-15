import VerifiedTalmud.Catalog
/-! 97a:7. Check the words for arranging the rods and removing them under the repeated negation. Assume a Torah requirement provisionally. Treat the implication from that requirement to overriding Shabbat as a separate premise of the objection. -/
namespace Talmud.RavasObjectionFromTheShowbreadRods
open Catalog

def words : List String := ["מותיב", "רבא", "לא", "סידור", "הקנים", "ולא", "נטילתן", "דוחות", "את", "השבת", "ואי", "סלקא", "דעתך", "דאורייתא", "אמאי", "אין", "דוחות", "את", "השבת"]

abbrev expected (required premise : Bool) := required && premise

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["מותיב", "רבא", "לא", "סידור", "הקנים", "ולא", "נטילתן", "דוחות", "את", "השבת"]) ∧
    ((words.drop 2).take 5 = ["לא","סידור","הקנים","ולא","נטילתן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["ואי", "סלקא", "דעתך", "דאורייתא", "אמאי", "אין", "דוחות", "את", "השבת"]) ∧
    (expected true p ≠ false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavasObjectionFromTheShowbreadRods
