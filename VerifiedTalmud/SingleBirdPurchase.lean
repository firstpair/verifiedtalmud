import VerifiedTalmud.Catalog
/-! 41b:4. A true flag means the single bird bought was a burnt offering, a false flag a sin offering. Compare the two alternatives Rav Pappa states. The fate of the purchased bird also differs, as the cited words record. -/
namespace Talmud.SingleBirdPurchase
open Catalog

def words : List String := ["אמר", "רב", "פפא", "כגון", "שלקח", "פרידה", "אחת", "אי", "עולה", "זבן", "מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו", "והאי", "עולה", "אזלא", "לנדבה", "אי", "חטאת", "זבן", "אין", "מוסיף", "ומביא", "חובתו", "מדמי", "עולתו", "והאי", "חטאת", "אזלא", "למיתה"]

abbrev adds (boughtBurnt : Bool) := boughtBurnt

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 8 = ["אי", "עולה", "זבן", "מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו"]) ∧
    (adds b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 5 = ["אי", "חטאת", "זבן", "אין", "מוסיף"] ∧
     (words.drop 28).take 4 = ["והאי", "חטאת", "אזלא", "למיתה"]) ∧
    (adds a = adds b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SingleBirdPurchase
