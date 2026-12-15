import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:23–24. The first flag marks a prohibition whose intentional violation brings karet, the second Rabbi Zeira’s rule. On that rule the tanna lists only karet prohibitions, not those punished by lashes. Items: 0 a karet prohibition, 1 misuse of consecrated property with its guilt offering. The guilt offering is listed although its intentional violation brings only lashes, which the rule does not predict. -/
namespace Talmud.KaretOnlyListAndTheGuiltOffering
open Catalog

def paragraph23 : List String := ["ורב", "אשי", "מאויריא", "אמר", "ר'", "זירא", "כי", "קתני", "זדונו", "כרת", "זדונו", "לאו", "לא", "קתני"]
def paragraph24 : List String := ["והרי", "אשם", "דזדונו", "לאו", "וקתני"]

def words : List String := paragraph23 ++ paragraph24
abbrev predicted (karet zeiraRule : Bool) : Bool := karet || !zeiraRule
abbrev listed (item : Nat) : Bool := item == 0 || item == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi-of-avireya» then decide ((words.drop 0).take 3 = ["ורב", "אשי", "מאויריא"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rav-ashi-of-avireya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 8 = ["כי", "קתני", "זדונו", "כרת", "זדונו", "לאו", "לא", "קתני"]) ∧
    (predicted true z = true ∧ predicted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence  :
    (inPassage «rav-ashi-of-avireya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 5 = ["והרי", "אשם", "דזדונו", "לאו", "וקתני"]) ∧
    (listed 1 = true ∧ predicted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretOnlyListAndTheGuiltOffering
