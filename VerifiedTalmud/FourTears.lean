import VerifiedTalmud.Catalog
/-! Sotah 42b:8–9. SOURCE: Rav Hisda's roster and Rava's interpretation.
MODEL: local reading of the two numeral forms and the five tokens in the roster.
The final place name belongs with Ishbi. No individual pairing is asserted. -/
namespace Talmud.FourTears
open Catalog

def namesInVerse : List String := ["סף", "ומדון", "גלית", "וישבי", "בנוב"]
def words : List String := ["ארבע", "דמעות", "שהורידה", "ערפה", "על", "חמותה", "זכתה", "ויצאו", "ממנה", "ארבעה", "גבורים"]

def countWord (s : String) : Nat :=
  if s = "ארבע" ∨ s = "ארבעה" then 4 else 0
def proposed (speaker subject : Person) (n : Nat) :=
  speaker = «rava» ∧ subject = «orpah» ∧
  n = countWord (words[0]?.getD "") ∧ n = countWord (words[9]?.getD "")

def roster (speaker : Person) (xs : List String) :=
  speaker = «rav-chisda» ∧ xs = ["סף","ומדון","גלית","וישבי","בנוב"]

theorem numeral (n : Nat) : proposed «rava» «orpah» n ↔ n = 4 := by
  have a : countWord (words[0]?.getD "") = 4 := by decide
  have b : countWord (words[9]?.getD "") = 4 := by decide
  simp [proposed, a, b]

theorem place : roster «rav-chisda» namesInVerse := by unfold roster; decide

theorem excess (n : Nat) (h : proposed «rava» «orpah» n) (xs : List String)
    (r : roster «rav-chisda» xs) : xs.length = n + 1 := by
  rw [r.2, (numeral _).mp h]
  rfl

theorem naive : ¬proposed «rava» «orpah» namesInVerse.length := by
  rw [numeral]
  decide

end Talmud.FourTears
