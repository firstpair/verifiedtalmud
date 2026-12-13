import VerifiedTalmud.Catalog
/-! 11b:16. Rav Dimi transmits Rabbi Yoḥanan’s analogy. In the two-condition model failure can arise from either of two defects. Changing only susceptibility can remedy a failure exactly when the origin requirement already holds and susceptibility is present. If a material fails and neither single change suffices, it must fail both conditions. Conversely a double failure cannot be repaired by either single change. -/
namespace Talmud.YohananAndTheTwoPropertiesOfRoofing
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "אמר", "קרא", "(דברים", "טז,", "יג)", "חג", "הסוכות", "תעשה", "לך", "מקיש", "סוכה", "לחגיגה", "מה", "חגיגה", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ", "אף", "סוכה", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]

def fits (fromSoil susceptible : Bool) := fromSoil && !susceptible

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 3 = ["מקיש", "סוכה", "לחגיגה"] ∧
     (words.drop 27).take 9 = ["אף", "סוכה", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]) ∧
    ((fits g s = false ∧ fits g (!s) = true) ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 9 = ["מה", "חגיגה", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"] ∧
     (words.drop 27).take 9 = ["אף", "סוכה", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ"]) ∧
    ((fits g s = false ∧ fits (!g) s = false ∧ fits g (!s) = false) ↔ g = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.YohananAndTheTwoPropertiesOfRoofing
