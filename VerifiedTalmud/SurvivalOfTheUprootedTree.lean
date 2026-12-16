import VerifiedTalmud.Catalog
/-! 1:3:2. Read the pronoun with the preceding mishna’s tree uprooted with its clump of soil. Capacity to survive supplies the stated exemption. Apply the same two-branch test to the intact and disturbed clump cases of the opening mishna. The separate remaining-root case is outside the model. -/
namespace Talmud.SurvivalOfTheUprootedTree
open Catalog

def words : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתָא", "אִם", "הָיָה", "יָכוֹל", "לִחְיוֹת", "פָּטוּר", "וְאִם", "לָאו", "חַיָיב."]

abbrev obligated1141 (survives : Bool) := !survives

theorem textualCase (s : Bool) :
    ((words.drop 1).take 10 = ["כֵּינִי", "מַתְנִיתָא", "אִם", "הָיָה", "יָכוֹל", "לִחְיוֹת", "פָּטוּר", "וְאִם", "לָאו", "חַיָיב."]) ∧
    (obligated1141 s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 3).take 8 = ["אִם", "הָיָה", "יָכוֹל", "לִחְיוֹת", "פָּטוּר", "וְאִם", "לָאו", "חַיָיב."]) ∧
    (obligated1141 a ≠ obligated1141 b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SurvivalOfTheUprootedTree
