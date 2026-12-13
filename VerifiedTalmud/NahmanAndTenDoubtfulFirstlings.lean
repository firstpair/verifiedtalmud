import VerifiedTalmud.Catalog
/-! 7a:3. For each separate example of ten doubtful firstlings, the ten replacement sheep remain the owner’s. Assuming all are in the same counting period, every such batch adds one complete group of ten, irrespective of the prior remainder. In the same combined tally, a single batch of ten leaves exactly one complete group precisely when there were fewer than ten sheep in the original tally. -/
namespace Talmud.NahmanAndTenDoubtfulFirstlings
open Catalog

def words : List String := ["אלא", "ספק", "פדיון", "פטר", "חמור", "וכדרב", "נחמן", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "ישראל", "שיש", "לו", "עשרה", "ספק", "פטרי", "חמור", "בתוך", "ביתו", "מפריש", "עליהן", "עשרה", "שיין", "ומעשרן", "והן", "שלו"]

def retained (lots existing : Nat) := 10*lots + existing

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 11).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 17).take 4 = ["עשרה", "ספק", "פטרי", "חמור"] ∧
     (words.drop 23).take 7 = ["מפריש", "עליהן", "עשרה", "שיין", "ומעשרן", "והן", "שלו"]) ∧
    (retained n k / 10 = n+k/10 ∧ retained n k % 10 = k%10) := by
  refine ⟨by decide, ?_⟩
  unfold retained
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 23).take 4 = ["מפריש", "עליהן", "עשרה", "שיין"] ∧
     (words.drop 27).take 3 = ["ומעשרן", "והן", "שלו"]) ∧
    (retained 1 k / 10 = 1 ↔ k < 10) := by
  refine ⟨by decide, ?_⟩
  unfold retained
  omega

end Talmud.NahmanAndTenDoubtfulFirstlings
