import VerifiedTalmud.Catalog
/-! 3:3:10. Restrict the positions to the ark, priests and people. The second direction is toward the holy. Exactly one must be the people. This compares the two named orientations without adding a compass direction. -/
namespace Talmud.FacingThePeopleAndTheHoly
open Catalog

def words : List String := ["אָרוֹן", "פָּנָיו", "כְּלַפֵּי", "הָעָם", "וְהַכֹּהֲנִים", "כְּלַפֵּי", "הָעָם.", "וְיִשְׂרָאֵל", "פְּנֵיהֶן", "כְּלַפֵּי", "הַקּוֹדֶשׁ."]

inductive Position1777 where | ark | priests | people deriving DecidableEq
abbrev towardPeople1777 : Position1777 → Bool | .ark | .priests => true | .people => false

theorem textualCase (p : Position1777) :
    ((words.drop 0).take 7 = ["אָרוֹן", "פָּנָיו", "כְּלַפֵּי", "הָעָם", "וְהַכֹּהֲנִים", "כְּלַפֵּי", "הָעָם."] ∧
     (words.drop 7).take 4 = ["וְיִשְׂרָאֵל", "פְּנֵיהֶן", "כְּלַפֵּי", "הַקּוֹדֶשׁ."]) ∧
    (towardPeople1777 p = true ↔ p = .ark ∨ p = .priests) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p q : Position1777) :
    ((words.drop 4).take 3 = ["וְהַכֹּהֲנִים", "כְּלַפֵּי", "הָעָם."] ∧
     (words.drop 7).take 4 = ["וְיִשְׂרָאֵל", "פְּנֵיהֶן", "כְּלַפֵּי", "הַקּוֹדֶשׁ."]) ∧
    (towardPeople1777 p ≠ towardPeople1777 q ↔ (p = .people ∧ q ≠ .people) ∨ (q = .people ∧ p ≠ .people)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.FacingThePeopleAndTheHoly
