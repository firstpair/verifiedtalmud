import VerifiedTalmud.Catalog
/-! 28b:2–3. The flags mark that the synagogue is in ruins and that pulling the grass would cause distress. Then the grass is left to grow. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. The flags mark that the synagogue is in use and that the aim is to keep grass from growing. Then it is swept and sprinkled. -/
namespace Talmud.GrassInRuinedSynagogues
open Catalog

def paragraph2 : List String := ["א\"ר", "יהודה", "אימתי", "בישובן", "אבל", "בחורבנן", "מניחין", "אותן", "ועולין", "בהן", "עשבים", "ולא", "יתלוש", "מפני", "עגמת", "נפש"]
def paragraph3 : List String := ["עשבים", "מאן", "דכר", "שמייהו", "חסורי", "מיחסרא", "והכי", "קתני", "ומכבדין", "אותן", "ומרביצין", "אותן", "כדי", "שלא", "יעלו", "בהן", "עשבים", "א\"ר", "יהודה", "אימתי", "בישובן", "אבל", "בחורבנן", "מניחין", "אותן", "לעלות", "עלו", "בהם", "עשבים", "לא", "יתלוש", "מפני", "עגמת", "נפש"]

def words : List String := paragraph2 ++ paragraph3
abbrev leaveGrassGrowing (ruined causesDistress : Bool) : Bool := ruined && causesDistress
abbrev sweepAndSprinkle (inUse preventGrass : Bool) : Bool := inUse && preventGrass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["אבל", "בחורבנן", "מניחין", "אותן", "ועולין", "בהן", "עשבים"]) ∧
    (leaveGrassGrowing r d = true ↔ r = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (u p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 9 = ["ומכבדין", "אותן", "ומרביצין", "אותן", "כדי", "שלא", "יעלו", "בהן", "עשבים"]) ∧
    (sweepAndSprinkle u p = true ↔ u = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

end Talmud.GrassInRuinedSynagogues
