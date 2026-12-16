import VerifiedTalmud.Catalog
/-! 2:2:1. Assume the words were read in the course of one of these activities. Hold all requirements outside intention and the three written features fixed. The three inputs mean square script, the prescribed scroll, and ink. A failure of any one defeats the combined test. -/
namespace Talmud.IntentionAndTheWrittenScroll
open Catalog

def words : List String := ["משנה:", "קְרָאָהּ", "סֵירוּגִין", "נִתְנַמְנֵם", "יָצָא.", "הָיָה", "כּוֹתְבָהּ", "דּוֹרְשָׁהּ", "וּמַגִּיהָהּ", "אִם", "כִּיוֵן", "לִבּוֹ", "יָצָא.", "וְאִם", "לָאו", "לֹא", "יָצָא.", "הָיְתָה", "כְּתוּבָה", "בַּסַּם", "וּבַסִּיקְרָא", "וּבַקּוֹמוֹס", "וּבַקַּנְקַנְתּוֹם", "עַל", "הַנְּיָיר", "וְעַל", "הַדִּיפְתְּרָא", "לֹא", "יָצָא", "עַד", "שֶׁתְּהֵא", "כְּתוּבָה", "אַשּׁוּרִית", "עַל", "הַסֵפֶר", "בַּדְּיוֹ:"]

abbrev medium1119 (square scroll ink : Bool) := square && scroll && ink
abbrev passes1119 (intended square scroll ink : Bool) := intended && medium1119 square scroll ink

theorem textualCase (s p i : Bool) :
    ((words.drop 5).take 12 = ["הָיָה", "כּוֹתְבָהּ", "דּוֹרְשָׁהּ", "וּמַגִּיהָהּ", "אִם", "כִּיוֵן", "לִבּוֹ", "יָצָא.", "וְאִם", "לָאו", "לֹא", "יָצָא."]) ∧
    (passes1119 true s p i ≠ passes1119 false s p i ↔ medium1119 s p i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases i <;> decide

theorem consequence (s p i : Bool) :
    ((words.drop 27).take 9 = ["לֹא", "יָצָא", "עַד", "שֶׁתְּהֵא", "כְּתוּבָה", "אַשּׁוּרִית", "עַל", "הַסֵפֶר", "בַּדְּיוֹ:"]) ∧
    (passes1119 true s p i = false ↔ s = false ∨ p = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases i <;> decide

end Talmud.IntentionAndTheWrittenScroll
