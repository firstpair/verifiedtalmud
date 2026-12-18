import VerifiedTalmud.Catalog
/-! 8:6:8. Treat provenance and use in worship as separate tests for the lamp or spices. The answer supplies the case of an idol belonging to a Jew. For these two exclusions alone, omitting the second leaves the same answer exactly when idolatrous use in the case implies the first classification. -/
namespace Talmud.WhyMentionIdolatrousLampsSeparately
open Catalog

def words : List String := ["וְלֹא", "עַל", "הַנֵּר", "וְהַבְּשָׂמִים", "שֶׁל", "עֲבוֹדָה", "זָרָה.", "וְלֹא", "הִיא", "שֶׁל", "גּוֹיִם", "הִיא", "שֶׁל", "עֲבוֹדָה", "זָרָה.", "תִּיפְתָּר", "בַּעֲבוֹדָה", "זָרָה", "שֶׁל", "יִשְׂרָאֵל."]

abbrev excluded1776 (gentile idolUse : Bool) := gentile || idolUse

theorem textualCase (g i : Bool) :
    ((words.drop 0).take 7 = ["וְלֹא", "עַל", "הַנֵּר", "וְהַבְּשָׂמִים", "שֶׁל", "עֲבוֹדָה", "זָרָה."] ∧
     (words.drop 15).take 5 = ["תִּיפְתָּר", "בַּעֲבוֹדָה", "זָרָה", "שֶׁל", "יִשְׂרָאֵל."]) ∧
    (excluded1776 g i ≠ g ↔ g = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

theorem consequence (g i : Bool) :
    ((words.drop 7).take 8 = ["וְלֹא", "הִיא", "שֶׁל", "גּוֹיִם", "הִיא", "שֶׁל", "עֲבוֹדָה", "זָרָה."] ∧
     (words.drop 15).take 5 = ["תִּיפְתָּר", "בַּעֲבוֹדָה", "זָרָה", "שֶׁל", "יִשְׂרָאֵל."]) ∧
    (excluded1776 g i = g ↔ (i = true → g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

end Talmud.WhyMentionIdolatrousLampsSeparately
