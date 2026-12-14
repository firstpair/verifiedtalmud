import VerifiedTalmud.Catalog
/-! 33b:15. Each case counts as one ruling in Rabbi’s favor. The flags mark following Rabbi in both cases and accepting the principle that the court’s power prevails, which Rav Naḥman cites in Shmuel’s name. Holding both is what needs an answer. -/
namespace Talmud.RabbiFollowedInBothCases
open Catalog

def words : List String := ["ורבא", "אמר", "רב", "נחמן", "הלכה", "כרבי", "בשתיהן", "ולית", "ליה", "לרב", "נחמן", "מה", "כח", "בית", "דין", "יפה", "והאמר", "רב", "נחמן", "אמר", "שמואל"]

abbrev casesFollowingRabbi (first second : Nat) : Nat := first + second
abbrev tension (followsRabbi acceptsCourtPower : Bool) := followsRabbi && acceptsCourtPower

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["רב", "נחמן", "הלכה"]) else
  if p = «rabi» then decide ((words.drop 4).take 2 = ["הלכה", "כרבי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (first second : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["ורבא", "אמר", "רב", "נחמן", "הלכה", "כרבי", "בשתיהן"]) ∧
    (first = 1 → second = 1 → casesFollowingRabbi first second = 2) := by
  refine ⟨by decide, ?_⟩
  unfold casesFollowingRabbi
  omega

theorem consequence (f c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 9 = ["ולית", "ליה", "לרב", "נחמן", "מה", "כח", "בית", "דין", "יפה"]) ∧
    (tension f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.RabbiFollowedInBothCases
