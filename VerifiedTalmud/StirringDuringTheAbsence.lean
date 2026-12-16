import VerifiedTalmud.Catalog
/-! 38b:1. The pot was placed on the stove in the closing line of 38a. Either return from the bathhouse or return from the synagogue ends the interval. The single assurance follows the entire disjunction. It concerns the stated order of placing and stirring. -/
namespace Talmud.StirringDuringTheAbsence
open Catalog

def words : List String := ["ומגיסה", "עד", "שתבא", "מבית", "המרחץ", "או", "מבית", "הכנסת", "ואינה", "חוששת"]

abbrev destinations468 := (words.drop 3).take 5

theorem textualCase  :
    ((words.drop 0).take 8 = ["ומגיסה", "עד", "שתבא", "מבית", "המרחץ", "או", "מבית", "הכנסת"]) ∧
    (destinations468 = ["מבית","המרחץ","או","מבית","הכנסת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 2 = ["ואינה", "חוששת"]) ∧
    (words.drop 8 = ["ואינה","חוששת"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StirringDuringTheAbsence
