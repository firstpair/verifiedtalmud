import VerifiedTalmud.Catalog
/-! 7b:5–6. The flags record that the offering has an owner after death and that this is meant strictly, the first side of Rav Ashi’s question. Had the statement not been meant strictly, no second offering would follow. Rav Pineḥas answers that he meant it strictly. -/
namespace Talmud.OwnerAfterDeathStrictly
open Catalog

def paragraph5 : List String := ["ורב", "פנחס", "בריה", "דרב", "אמי", "אמר", "יש", "בעלים", "לאחר", "מיתה", "אמר", "ליה", "רב", "אשי", "לרב", "פנחס", "בריה", "דרב", "אמי", "דוקא", "קאמר", "מר", "יש", "בעלים", "לאחר", "מיתה", "ובעי", "לאיתויי", "עולה", "אחריתי", "או", "דלמא", "דאי", "איכא", "כמה", "עשה", "גביה", "מכפרא"]
def paragraph6 : List String := ["א\"ל", "דוקא", "קאמינא"]

def words : List String := paragraph5 ++ paragraph6
abbrev anotherOffering (ownerAfterDeath strictly : Bool) := ownerAfterDeath && strictly

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas-b-rav-ami» then decide ((words.drop 1).take 4 = ["פנחס", "בריה", "דרב", "אמי"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rav-pinehas-b-rav-ami» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 11 = ["דוקא", "קאמר", "מר", "יש", "בעלים", "לאחר", "מיתה", "ובעי", "לאיתויי", "עולה", "אחריתי"]) ∧
    (anotherOffering o s = true ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-pinehas-b-rav-ami» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 2 = ["דוקא", "קאמינא"]) ∧
    (anotherOffering o false = false ∧ (anotherOffering true true = true ∨ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OwnerAfterDeathStrictly
