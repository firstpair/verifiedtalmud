import VerifiedTalmud.Catalog
/-! 64a:9–10. A fixed cycle needs three sightings on the same interval, but a single sighting already makes the woman concerned for that day. Both the accustomed day and the new day are forbidden; another day, such as the seventeenth, is not. -/
namespace Talmud.OneSightingRaisesConcern
open Catalog

def paragraph9 : List String := ["שאין", "האשה", "קובעת", "לה", "וסת", "עד", "שתקבענה", "וכו'", "א\"ר", "פפא", "לא", "אמרן", "אלא", "למקבעה", "אבל", "למיחש", "לה", "בחדא", "זימנא", "חיישא"]
def paragraph10 : List String := ["מאי", "קמ\"ל", "תנינא", "היתה", "למודה", "להיות", "רואה", "יום", "חמשה", "עשר", "ושינתה", "ליום", "עשרים", "זה", "וזה", "אסורין"]

def words : List String := paragraph9 ++ paragraph10
abbrev fixedCycle (times : Nat) : Bool := decide (times ≥ 3)
abbrev concern (times : Nat) : Bool := decide (times ≥ 1)
abbrev forbiddenDay (usual seen day : Nat) : Bool := day == usual || day == seen

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 6 = ["א\"ר", "פפא", "לא", "אמרן", "אלא", "למקבעה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 4 = ["לא", "אמרן", "אלא", "למקבעה"]) ∧
    (fixedCycle 3 = true ∧ fixedCycle 2 = false ∧ concern 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 23).take 13 = ["היתה", "למודה", "להיות", "רואה", "יום", "חמשה", "עשר", "ושינתה", "ליום", "עשרים", "זה", "וזה", "אסורין"]) ∧
    (forbiddenDay 15 20 15 = true ∧ forbiddenDay 15 20 20 = true ∧ forbiddenDay 15 20 17 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneSightingRaisesConcern
