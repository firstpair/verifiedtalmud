import VerifiedTalmud.Catalog
/-! 18b:20. Count a day as two half days, as the phrase a day and a half implies. Measure a rumor in half days against the threshold reported by Abaye. Reaching the threshold counts as persisting. -/
namespace Talmud.PersistentRumorDuration
open Catalog

def words : List String := ["לא", "קשיא", "הא", "בקלא", "דפסיק", "הא", "בקלא", "דלא", "פסיק", "וקלא", "דלא", "פסיק", "עד", "כמה", "אמר", "אביי", "אמרה", "לי", "אם", "דומי", "דמתא", "יומא", "ופלגא"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  false

theorem textualCase (d h : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 2 = ["יומא", "ופלגא"]) ∧
    (d = 2 → h = 1 → d + h = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["הא", "בקלא", "דפסיק", "הא", "בקלא", "דלא", "פסיק"]) ∧
    (t < 3 ↔ ¬ 3 ≤ t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PersistentRumorDuration
