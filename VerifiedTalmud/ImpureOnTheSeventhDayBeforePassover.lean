import VerifiedTalmud.Catalog
/-! 94a:1. Corpse impurity lasts seven days. Even when his seventh day falls on the eve of Passover the Torah defers him to the second Passover. The first flag marks corpse impurity, the second impurity from a creeping animal, the third Rav Yehuda’s view. For Rav Yehuda the Torah itself defers one impure through a creeping animal as well. -/
namespace Talmud.ImpureOnTheSeventhDayBeforePassover
open Catalog

def words : List String := ["לרב", "יהודה", "לא", "קשיא", "טמא", "שרץ", "רחמנא", "דחייה", "דכתיב", "(במדבר", "ט,", "י)", "איש", "איש", "כי", "יהיה", "טמא", "לנפש", "מי", "לא", "עסקינן", "שחל", "שביעי", "שלו", "להיות", "בערב", "הפסח", "ואפילו", "הכי", "אמר", "רחמנא", "לידחי"]

abbrev corpseDays : Nat := 7
abbrev deferred (dayOfImpurity : Nat) : Bool := decide (dayOfImpurity ≤ corpseDays)
abbrev deferredBy (corpse creepingAnimal yehuda : Bool) : Bool := corpse || (yehuda && creepingAnimal)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 6 = ["שחל", "שביעי", "שלו", "להיות", "בערב", "הפסח"]) ∧
    (deferred 7 = true ∧ deferred 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s y : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 4 = ["טמא", "שרץ", "רחמנא", "דחייה"]) ∧
    (deferredBy c true true = true ∧ deferredBy true s y = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases y <;> decide

end Talmud.ImpureOnTheSeventhDayBeforePassover
