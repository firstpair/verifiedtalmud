import VerifiedTalmud.Catalog
/-! 147a:11. Record the two explicit configurations. Other numbers return no judgment in this model. Both examples total eleven when people and towels are added, yet the carrying rulings differ. -/
namespace Talmud.OneBatherAndTenTowels
open Catalog

def words : List String := ["מתני׳", "הרוחץ", "במי", "מערה", "ובמי", "טבריא", "ונסתפג", "אפילו", "בעשר", "אלונטיאות", "לא", "יביאם", "בידו", "אבל", "עשרה", "בני", "אדם", "מסתפגין", "באלונטית", "אחת", "פניהם", "ידיהם", "ורגליהם", "ומביאין", "אותן", "בידן"]

abbrev verdict (people towels : Nat) : Option Bool := if people = 1 ∧ towels = 10 then some false else if people = 10 ∧ towels = 1 then some true else none

theorem textualCase  :
    ((words.drop 6).take 7 = ["ונסתפג", "אפילו", "בעשר", "אלונטיאות", "לא", "יביאם", "בידו"]) ∧
    (verdict 1 10 = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["אבל", "עשרה", "בני", "אדם", "מסתפגין", "באלונטית", "אחת"] ∧
     (words.drop 23).take 3 = ["ומביאין", "אותן", "בידן"]) ∧
    (¬ ∃ f : Nat → Option Bool, f (1+10) = verdict 1 10 ∧ f (10+1) = verdict 10 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h,k⟩; have bad : verdict 1 10 = verdict 10 1 := h.symm.trans k; contradiction

end Talmud.OneBatherAndTenTowels
