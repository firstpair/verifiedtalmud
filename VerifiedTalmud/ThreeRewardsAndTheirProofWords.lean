import VerifiedTalmud.Catalog
/-! 10a:1. The opening completes the proof about wisdom from 9b. The remaining terms are linked to the ability to give and to mastery of aggada. The recurrence of honor supplies the final verbal connection. -/
namespace Talmud.ThreeRewardsAndTheirProofWords
open Catalog

def words : List String := ["ימצא", "חיים", "בעלי", "עושר", "דכתיב", "צדקה", "בעלי", "אגדה", "דכתיב", "וכבוד", "כתיב", "הכא", "וכבוד", "וכתיב", "התם", "(משלי", "ג,", "לה)", "כבוד", "חכמים", "ינחלו"]

abbrev proofs526 := [("wisdom","life"),("wealth","charity"),("aggada","honor")]

theorem textualCase  :
    ((words.drop 0).take 10 = ["ימצא", "חיים", "בעלי", "עושר", "דכתיב", "צדקה", "בעלי", "אגדה", "דכתיב", "וכבוד"]) ∧
    (proofs526.map Prod.snd = ["life","charity","honor"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 11 = ["כתיב", "הכא", "וכבוד", "וכתיב", "התם", "(משלי", "ג,", "לה)", "כבוד", "חכמים", "ינחלו"]) ∧
    (proofs526.getLast? = some ("aggada","honor")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRewardsAndTheirProofWords
