import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:21–22. The flag marks a place that has an expert. He gives the same number, three, for permitting a firstborn and for releasing a vow. -/
namespace Talmud.ThreeLaymenWhereNoExpert
open Catalog

def paragraph21 : List String := ["אי", "ממתניתין", "הוה", "אמינא", "במקום", "מומחה", "קמ\"ל", "במקום", "שאין", "מומחה", "אין", "במקום", "שיש", "מומחה", "לא"]
def paragraph22 : List String := ["אמר", "רב", "חייא", "בר", "עמרם", "ג'", "מתירין", "את", "הבכור", "במקום", "שאין", "מומחה", "ג'", "מתירין", "את", "הנדר", "במקום", "שאין", "חכם", "ג'", "מתירין", "את", "הבכור", "במקום", "שאין", "מומחה"]

def words : List String := paragraph21 ++ paragraph22
abbrev laymenSuffice (count : Nat) (expertPresent : Bool) := decide (count = 3) && !expertPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-amram» then decide ((words.drop 17).take 3 = ["חייא", "בר", "עמרם"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-hiyya-b-amram» = true ∧
     (words.drop 7).take 8 = ["במקום", "שאין", "מומחה", "אין", "במקום", "שיש", "מומחה", "לא"]) ∧
    (laymenSuffice 3 e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-hiyya-b-amram» = true ∧
     (words.drop 28).take 6 = ["מתירין", "את", "הנדר", "במקום", "שאין", "חכם"]) ∧
    (laymenSuffice 3 false = true ∧ laymenSuffice 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeLaymenWhereNoExpert
