import VerifiedTalmud.Catalog
/-! 18b:5. The practice of Rav and Rav Naḥman is introduced in paragraph two. The alternative describes designation for seclusion without consummation. Model only the extra pressure attributed to lack of access. Compare the baskets with consumption held fixed. The distinction is visible before anyone eats. This is the logic of the analogy, without quantifying actual desire. -/
namespace Talmud.AvailabilityInTheBreadAnalogy
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "יחודי", "הוו", "מיחדי", "להו", "לפי", "שאינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו", "פת", "בסלו"]

abbrev pressure961 (available consumed : Bool) := !consumed && !available

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["יחודי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 3 = ["הוו", "מיחדי", "להו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["ואי", "בעית", "אימא", "יחודי", "הוו", "מיחדי", "להו"]) ∧
    (pressure961 a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 13 = ["לפי", "שאינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו", "פת", "בסלו"]) ∧
    (pressure961 true c ≠ pressure961 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AvailabilityInTheBreadAnalogy
