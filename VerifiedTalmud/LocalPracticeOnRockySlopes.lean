import VerifiedTalmud.Catalog
/-! 5:2:10. For madder on rocky slopes, test each method against its own local custom. Harrowing follows the aligned translation of לנכש. Model only the warrant supplied by custom in this passage. -/
namespace Talmud.LocalPracticeOnRockySlopes
open Catalog

def words : List String := ["וְכֵן", "בְּצָלִים", "הַקַּיְצוֹנִים.", "קַטִינָאֵי.", "מוֹדִין", "בְּפוּאָה", "שֶׁל", "צְילָעוֹת", "פֵּיטְרָא.", "וְתַנֵּי", "עֲלָהּ", "מָקוֹם", "שֶׁנָהֲגוּ", "לַחֲרוֹשׁ", "יַחֲרוֹשׁ", "לְנַכֵּשׁ", "יְנַכֵּשׁ."]

abbrev permitted1200 (ploughCustom harrowCustom askPlough : Bool) := if askPlough then ploughCustom else harrowCustom

theorem textualCase (p h : Bool) :
    ((words.drop 11).take 6 = ["מָקוֹם", "שֶׁנָהֲגוּ", "לַחֲרוֹשׁ", "יַחֲרוֹשׁ", "לְנַכֵּשׁ", "יְנַכֵּשׁ."]) ∧
    (permitted1200 p h true ≠ permitted1200 p h false ↔ p ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (a : Bool) :
    ((words.drop 4).take 13 = ["מוֹדִין", "בְּפוּאָה", "שֶׁל", "צְילָעוֹת", "פֵּיטְרָא.", "וְתַנֵּי", "עֲלָהּ", "מָקוֹם", "שֶׁנָהֲגוּ", "לַחֲרוֹשׁ", "יַחֲרוֹשׁ", "לְנַכֵּשׁ", "יְנַכֵּשׁ."]) ∧
    (permitted1200 true false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LocalPracticeOnRockySlopes
