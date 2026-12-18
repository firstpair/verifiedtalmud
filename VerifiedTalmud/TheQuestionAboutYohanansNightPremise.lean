import VerifiedTalmud.Catalog
/-! 8a:11. Model the premise questioned about Rabbi Yohanan by including or excluding night sightings toward three. Assume no other impediment. The aligned explanation refers back to two at night and one by day. Under this reconstruction failure to reach three picks out the premise under challenge. -/
namespace Talmud.TheQuestionAboutYohanansNightPremise
open Catalog

def words : List String := ["ומי", "א\"ר", "יוחנן", "לילה", "מחוסר", "זמן"]

abbrev count1519 (nightEligible : Bool) (night day : Nat) := day + if nightEligible then night else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["ומי", "א\"ר", "יוחנן", "לילה", "מחוסר", "זמן"]) ∧
    ((count1519 false n d < 3 ∧ 3 ≤ count1519 true n d) ↔ d < 3 ∧ 3 ≤ d + n) := by
  refine ⟨by decide, ?_⟩
  simp [count1519]

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["ומי", "א\"ר", "יוחנן", "לילה", "מחוסר", "זמן"]) ∧
    (count1519 e 2 1 < 3 ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheQuestionAboutYohanansNightPremise
