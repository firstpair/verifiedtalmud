import VerifiedTalmud.Catalog
/-! 1:3:19. Number places in the direction of travel, with Akhzib at the boundary. The answer includes the town itself. Consider only this geographic exemption. Compare the stated rule with one starting at the next stop. -/
namespace Talmud.AkhzibItself
open Catalog

def words : List String := ["מִן", "גְּזִיב", "וּלְהַלָּן", "פָּטוּר", "מִן", "הַדְּמַאי.", "כְּזִיב", "עַצְמָהּ", "מַה", "הִיא.", "תַּנִּי", "גְּזִיב", "עַצְמָהּ", "פְּטוּרִין", "מִן", "הַדְּמַאי."]

abbrev exempt1780 (edge place : Nat) := decide (edge ≤ place)

theorem textualCase (edge n : Nat) :
    ((words.drop 0).take 6 = ["מִן", "גְּזִיב", "וּלְהַלָּן", "פָּטוּר", "מִן", "הַדְּמַאי."] ∧
     (words.drop 10).take 6 = ["תַּנִּי", "גְּזִיב", "עַצְמָהּ", "פְּטוּרִין", "מִן", "הַדְּמַאי."]) ∧
    (exempt1780 edge (edge+n) = true ∧ exempt1780 edge edge = true) := by
  refine ⟨by decide, ?_⟩
  simp [exempt1780]

theorem consequence (edge place : Nat) :
    ((words.drop 6).take 4 = ["כְּזִיב", "עַצְמָהּ", "מַה", "הִיא."] ∧
     (words.drop 10).take 6 = ["תַּנִּי", "גְּזִיב", "עַצְמָהּ", "פְּטוּרִין", "מִן", "הַדְּמַאי."]) ∧
    (exempt1780 edge place ≠ decide (edge < place) ↔ place = edge) := by
  refine ⟨by decide, ?_⟩
  by_cases h : edge ≤ place <;> by_cases k : edge < place <;> simp [exempt1780, h, k] <;> omega

end Talmud.AkhzibItself
