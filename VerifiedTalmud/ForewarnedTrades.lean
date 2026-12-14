import VerifiedTalmud.Catalog
/-! 21b:3. Count the teacher of children, planter, butcher, bloodletter and town scribe. The flag marks a loss that cannot be recovered. -/
namespace Talmud.ForewarnedTrades
open Catalog

def words : List String := ["ואמר", "רבא", "מקרי", "ינוקא", "שתלא", "טבחא", "ואומנא", "וסופר", "מתא", "כולן", "כמותרין", "ועומדין", "נינהו", "כללא", "דמילתא", "כל", "פסידא", "דלא", "הדר", "מותרה", "ועומד", "הוא"]

abbrev needsWarning (irreversible : Bool) := !irreversible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n w : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["מקרי", "ינוקא", "שתלא", "טבחא", "ואומנא", "וסופר", "מתא"]) ∧
    (n = 5 → w ≤ n → (n - w) + w = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["כל", "פסידא", "דלא", "הדר", "מותרה", "ועומד", "הוא"]) ∧
    (needsWarning i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ForewarnedTrades
