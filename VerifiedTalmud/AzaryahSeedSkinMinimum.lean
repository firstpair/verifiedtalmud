import VerifiedTalmud.Catalog
/-! 34b:1. Take the final position on seeds and skin. Do not convert Rabbi Akiva’s separate volume measure into a count. Hold the total number of pieces fixed, replacing one existing skin. -/
namespace Talmud.AzaryahSeedSkinMinimum
open Catalog

def words : List String := ["משנה", "ראשונה", "אומרת", "עד", "שישתה", "רביעית", "יין", "רבי", "עקיבא", "אומר", "אפי'", "שרה", "פיתו", "ביין", "ויש", "בה", "כדי", "לצרף", "כזית", "חייב", "וחייב", "על", "היין", "בפני", "עצמו", "ועל", "הענבים", "בפני", "עצמן", "ועל", "החרצנים", "בפני", "עצמן", "ועל", "הזגים", "בפני", "עצמן", "ר'", "אלעזר", "בן", "עזריה", "אומר", "אין", "חייב", "עד", "שיאכל", "שני", "חרצנים", "וזג"]

def components (seeds skins : Nat) := 2 ≤ seeds ∧ 1 ≤ skins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 40).take 1 = ["עזריה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  false

theorem textualCase (s k : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 38).take 4 = ["אלעזר", "בן", "עזריה", "אומר"] ∧
     (words.drop 46).take 3 = ["שני", "חרצנים", "וזג"]) ∧
    (s+k=3 → (components s k ↔ s=2 ∧ k=1)) := by
  refine ⟨by decide, ?_⟩
  unfold components
  omega

theorem consequence (s k : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 4 = ["ועל", "החרצנים", "בפני", "עצמן"] ∧
     (words.drop 46).take 3 = ["שני", "חרצנים", "וזג"]) ∧
    (0 < k → ((¬ components s k ∧ components (s+1) (k-1)) ↔ s=1 ∧ 2 ≤ k)) := by
  refine ⟨by decide, ?_⟩
  unfold components
  omega

end Talmud.AzaryahSeedSkinMinimum
