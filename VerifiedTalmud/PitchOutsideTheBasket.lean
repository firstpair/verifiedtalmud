import VerifiedTalmud.Catalog
/-! 12a:22–23. The flag records pitch on the inside. The teaching places clay inside and pitch outside. Compare two candidate readings by a single flag each. The second view begins in this paragraph and is completed in the next. -/
namespace Talmud.PitchOutsideTheBasket
open Catalog

def paragraph22 : List String := ["ותחמרה", "בחמר", "ובזפת", "תנא", "חמר", "מבפנים", "וזפת", "מבחוץ", "כדי", "שלא", "יריח", "אותו", "צדיק", "ריח", "רע"]
def paragraph23 : List String := ["ותשם", "בה", "את", "הילד", "ותשם", "בסוף", "רבי", "אלעזר", "אומר", "ים", "סוף", "רבי", "שמואל", "בר", "נחמני", "אמר"]

def words : List String := paragraph22 ++ paragraph23
abbrev smelled (pitchInside : Bool) := pitchInside
abbrev sameReading (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 27).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 4).take 4 = ["חמר", "מבפנים", "וזפת", "מבחוץ"]) ∧
    (smelled i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 19).take 7 = ["ותשם", "בסוף", "רבי", "אלעזר", "אומר", "ים", "סוף"]) ∧
    (sameReading a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PitchOutsideTheBasket
