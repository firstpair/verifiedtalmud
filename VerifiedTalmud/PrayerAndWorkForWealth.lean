import VerifiedTalmud.Catalog
/-! 70b:14–15. One without the other is not enough. The first flag marks prayer, the second work. Marry a woman fit for him. Fitness is modeled as equal family standing, an assumption of the model; the rest of the answer is in the next paragraph. -/
namespace Talmud.PrayerAndWorkForWealth
open Catalog

def paragraph14 : List String := ["מאי", "קמ\"ל", "דהא", "בלא", "הא", "לא", "סגי"]
def paragraph15 : List String := ["מה", "יעשה", "אדם", "ויהיו", "לו", "בנים", "זכרים", "אמר", "להם", "ישא", "אשה", "ההוגנת", "לו"]

def words : List String := paragraph14 ++ paragraph15
abbrev wealth (prayer work : Bool) : Bool := prayer && work
abbrev fitMatch (hisStanding herStanding : Nat) : Bool := hisStanding == herStanding

theorem textualCase (w : Bool) :
    ((words.drop 2).take 5 = ["דהא", "בלא", "הא", "לא", "סגי"]) ∧
    (wealth true false = false ∧ wealth w false = false ∧ wealth true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 16).take 4 = ["ישא", "אשה", "ההוגנת", "לו"]) ∧
    (fitMatch 2 2 = true ∧ fitMatch 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerAndWorkForWealth
