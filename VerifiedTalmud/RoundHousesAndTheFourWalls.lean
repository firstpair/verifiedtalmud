import VerifiedTalmud.Catalog
/-! 8b:11. Below the verse says “wall, walls” and above it says “wall, walls”: two mentions of two words, four in all. A round house (no corners), a two-sided, a three-cornered or a five-cornered house cannot become impure; only a four-cornered one can. The function takes the number of corners. -/
namespace Talmud.RoundHousesAndTheFourWalls
open Catalog

def words : List String := ["ת\"ר", "בית", "עגול", "דיגון", "טריגון", "פונטיגון", "אינו", "מטמא", "בנגעים", "טטרגון", "מטמא", "בנגעים", "מ\"ט", "למטה", "הוא", "אומר", "(ויקרא", "יד,", "לז)", "קיר", "קירות", "למעלה", "הוא", "אומר", "קיר", "קירות", "הרי", "כאן", "ארבע:"]

abbrev wallsMentioned : Nat := 2 + 2
abbrev susceptible (corners : Nat) : Bool := decide (corners = 4)

theorem textualCase  :
    ((words.drop 24).take 5 = ["קיר", "קירות", "הרי", "כאן", "ארבע:"]) ∧
    (wallsMentioned = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["טטרגון", "מטמא", "בנגעים"]) ∧
    (susceptible 4 = true ∧ susceptible 0 = false ∧ susceptible 3 = false ∧ susceptible 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoundHousesAndTheFourWalls
