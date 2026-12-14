import VerifiedTalmud.Catalog
/-! 12b:22. The flags record a pause in drinking and any dilution with water. Other conditions of liability are held fixed. Both exempting circumstances must be absent. -/
namespace Talmud.WineInterruptionExemption
open Catalog

def words : List String := ["אכל", "אוכלין", "טמאין", "ושתה", "משקין", "טמאין", "שתה", "רביעית", "יין", "ונכנס", "למקדש", "ושהה", "כדי", "אכילת", "פרס", "חייב", "רבי", "אליעזר", "אומר", "אם", "פסק", "בה", "או", "אם", "נתן", "בו", "מים", "כל", "שהוא", "פטור:"]

abbrev liableE (paused diluted : Bool) := !(paused || diluted)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 11 = ["אם", "פסק", "בה", "או", "אם", "נתן", "בו", "מים", "כל", "שהוא", "פטור:"]) ∧
    (liableE p d = false ↔ p = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 5 = ["שתה", "רביעית", "יין", "ונכנס", "למקדש"]) ∧
    (liableE p d = true ↔ p = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.WineInterruptionExemption
