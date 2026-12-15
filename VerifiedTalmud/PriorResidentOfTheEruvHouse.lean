import VerifiedTalmud.Catalog
/-! 5:9:4. Compare building age with continuity of the prior resident as the relevant meaning of old. Keep the resident’s status fixed. -/
namespace Talmud.PriorResidentOfTheEruvHouse
open Catalog

def words : List String := ["מְעָרְבִין", "בְּבַיִת", "יָשָׁן.", "אָמַר", "רִבִּי", "אָבִין.", "וּבְדִיּוּר", "יָשָׁן", "הִיא", "מַתְנִיתָא."]

abbrev literalHouse (oldBuilding _priorResident : Bool) := oldBuilding
abbrev abin (_oldBuilding priorResident : Bool) := priorResident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 3).take 3 = ["אָמַר", "רִבִּי", "אָבִין."]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 3 = ["מְעָרְבִין", "בְּבַיִת", "יָשָׁן."] ∧
     (words.drop 6).take 4 = ["וּבְדִיּוּר", "יָשָׁן", "הִיא", "מַתְנִיתָא."]) ∧
    (literalHouse h r ≠ abin h r ↔ h ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 6).take 4 = ["וּבְדִיּוּר", "יָשָׁן", "הִיא", "מַתְנִיתָא."]) ∧
    (abin true r = abin false r ∧ abin true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PriorResidentOfTheEruvHouse
