import VerifiedTalmud.Catalog
/-! 4:3:1. The flag says whether he collected them in his hand. He must tithe. -/
namespace Talmud.PeelingBarleyOneByOne
open Catalog

def words : List String := ["משנה:", "הַמְקַלֵּף", "בִּשְׂעוֹרִים", "מְקַלֵּף", "אַחַת", "אַחַת", "וְאוֹכֵל.", "וְאִם", "קִילֵּף", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "חַיָיב.", "הַמּוֹלֵל", "מְלִילוֹת", "שֶׁל", "חִיטִּים", "מְנַפֵּיחַ", "עַל", "יָד", "עַל", "יָד", "וְאוֹכֵל.", "וְאִם", "נִיפַּח", "וְנָתַן", "לְתוֹךְ", "חֵיקוֹ", "חַיָיב."]

abbrev obligated2817 (collected : Bool) : Bool := collected

theorem textualCase  :
    ((words.drop 1).take 6 = ["הַמְקַלֵּף", "בִּשְׂעוֹרִים", "מְקַלֵּף", "אַחַת", "אַחַת", "וְאוֹכֵל."]) ∧
    (obligated2817 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["וְאִם", "קִילֵּף", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "חַיָיב."]) ∧
    (obligated2817 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeelingBarleyOneByOne
