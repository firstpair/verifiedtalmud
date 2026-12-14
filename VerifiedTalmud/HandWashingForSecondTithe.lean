import VerifiedTalmud.Catalog
/-! 18b:8–9. Levels: 0 ordinary food, 1 second tithe, 2 teruma, 3 consecrated food. The model records what one who needs rabbinic immersion may not eat; Rabbi Meir permits second tithe. The Sages extend the prohibition to second tithe, while ordinary food stays permitted on both views. -/
namespace Talmud.HandWashingForSecondTithe
open Catalog

def paragraph8 : List String := ["בשלמא", "מעשר", "אמעשר", "לא", "קשיא", "הא", "ר'", "מאיר", "והא", "רבנן"]
def paragraph9 : List String := ["דתנן", "כל", "הטעון", "ביאת", "מים", "מדברי", "סופרים", "מטמא", "את", "הקודש", "ופוסל", "את", "התרומה", "ומותר", "לחולין", "ולמעשר", "דברי", "רבי", "מאיר", "וחכמים", "אוסרים", "במעשר", "אלא", "חולין", "אחולין", "קשיא"]

def words : List String := paragraph8 ++ paragraph9
abbrev barred (meir : Bool) (level : Nat) : Bool := decide (level ≥ (if meir then 2 else 1))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "מעשר", "אמעשר", "לא", "קשיא"]) ∧
    (barred true 1 = false ∧ barred true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 3 = ["וחכמים", "אוסרים", "במעשר"]) ∧
    (barred false 1 = true ∧ barred false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandWashingForSecondTithe
