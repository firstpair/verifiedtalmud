import VerifiedTalmud.Catalog
/-! 22b:14. Hold both acts fixed. Under a single prohibition of eating, drinking is included. Two express prohibitions yield two offerings. For all three breads or all three liquids consumed, enumeration adds two offerings compared with the general wording. -/
namespace Talmud.TheOathAndTheEnumeratedFoods
open Catalog

def words : List String := ["מתני׳", "שבועה", "שלא", "אוכל", "ואכל", "ושתה", "אינו", "חייב", "אלא", "אחת", "שבועה", "שלא", "אוכל", "ושלא", "אשתה", "ואכל", "ושתה", "חייב", "שתים", "שבועה", "שלא", "אוכל", "ואכל", "פת", "חטין", "ופת", "שעורין", "ופת", "כוסמין", "אינו", "חייב", "אלא", "אחת", "שבועה", "שלא", "אוכל", "פת", "חטין", "ופת", "שעורין", "ופת", "כוסמין", "ואכל", "חייב", "על", "כל", "אחת", "ואחת", "שבועה", "שלא", "אשתה", "ושתה", "משקין", "הרבה", "אינו", "חייב", "אלא", "אחת", "שבועה", "שלא", "אשתה", "יין", "ושמן", "ודבש", "ושתה", "חייב", "על", "כל", "אחת", "ואחת"]

abbrev count270 (separate : Bool) (breaches : Nat) := if separate then breaches else min 1 breaches

theorem textualCase  :
    ((words.drop 1).take 9 = ["שבועה", "שלא", "אוכל", "ואכל", "ושתה", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 13).take 6 = ["ושלא", "אשתה", "ואכל", "ושתה", "חייב", "שתים"]) ∧
    (count270 false 2 = 1 ∧ count270 true 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 12 = ["פת", "חטין", "ופת", "שעורין", "ופת", "כוסמין", "ואכל", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 61).take 9 = ["יין", "ושמן", "ודבש", "ושתה", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (count270 true 3 = 3 ∧ count270 false 3 = 1 ∧ count270 true 3 - count270 false 3 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOathAndTheEnumeratedFoods
