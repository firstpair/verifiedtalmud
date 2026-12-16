import VerifiedTalmud.Catalog
/-! 1:5:3. Model only the two declarations addressed by the school comparison. Hold inclusion of the poor fixed. Contrast with an explicit benchmark requiring inclusion of both groups. The attribution is to the school collectively. -/
namespace Talmud.TheSchoolBehindThePoorOnlyDeclaration
open Catalog

def words : List String := ["מַתְנִיתִין", "דְּבֵית", "שַׁמַּיי", "הִיא", "דְּבֵית", "שַׁמַּיי", "אוֹמְרִים", "הֶבְקֵּר", "עֲנִיִּים", "הֶפְקֵר."]

abbrev shammai1144 (poor _rich : Bool) := poor
abbrev inclusive1144 (poor rich : Bool) := poor && rich

theorem textualCase (r : Bool) :
    ((words.drop 0).take 10 = ["מַתְנִיתִין", "דְּבֵית", "שַׁמַּיי", "הִיא", "דְּבֵית", "שַׁמַּיי", "אוֹמְרִים", "הֶבְקֵּר", "עֲנִיִּים", "הֶפְקֵר."]) ∧
    (shammai1144 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p r : Bool) :
    ((words.drop 4).take 6 = ["דְּבֵית", "שַׁמַּיי", "אוֹמְרִים", "הֶבְקֵּר", "עֲנִיִּים", "הֶפְקֵר."]) ∧
    (shammai1144 p r ≠ inclusive1144 p r ↔ p = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.TheSchoolBehindThePoorOnlyDeclaration
