import VerifiedTalmud.Catalog
/-! 2:1:1–2. Follow the supplied translation identifying the foreign audience as Greek speakers. For an ordered written reading either the Hebrew or the matching Greek case suffices. The repeated appeal to their writing gives independent constraints even in the permitted Greek case. -/
namespace Talmud.OrderScriptAndTheGreekListener
open Catalog

def paragraph1 : List String := ["משנה:", "הַקּוֹרֵא", "אֶת", "הַמְּגִילָּה", "לְמַפְרֵעַ", "לֹא", "יָצָא.", "קְרָאָהּ", "עַל", "פֶּה", "קְרָאָהּ", "תַּרְגּוּם", "בְּכָל", "לָשׁוֹן", "לֹא", "יָצָא.", "אֲבָל", "קוֹרִין", "אוֹתָהּ", "לַלּוֹעֲזוֹת", "בְּלַעַז.", "וְהַלּוֹעֵז", "שֶׁשָּׁמַע", "אַשּׁוּרִית", "יָצָא:"]
def paragraph2 : List String := ["הלכה:", "הַקּוֹרֵא", "אֶת", "הַמְּגִילָּה", "לְמַפְרֵעַ", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם.", "קְרָאָהּ", "עַל", "פֶּה", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם.", "קְרָאָהּ", "תַּרְגּוּם", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם.", "בְּכָל", "לָשׁוֹן", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם", "וְכִלְשׁוֹנָם."]

def words : List String := paragraph1 ++ paragraph2
abbrev reading394 (ordered written hebrew greekAudience greekText : Bool) := ordered && written && (hebrew || (greekAudience && greekText))

theorem textualCase (h g : Bool) :
    ((words.drop 16).take 9 = ["אֲבָל", "קוֹרִין", "אוֹתָהּ", "לַלּוֹעֲזוֹת", "בְּלַעַז.", "וְהַלּוֹעֵז", "שֶׁשָּׁמַע", "אַשּׁוּרִית", "יָצָא:"]) ∧
    (reading394 true true h true g = (h || g)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

theorem consequence (o w : Bool) :
    ((words.drop 26).take 8 = ["הַקּוֹרֵא", "אֶת", "הַמְּגִילָּה", "לְמַפְרֵעַ", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם."] ∧
     (words.drop 34).take 7 = ["קְרָאָהּ", "עַל", "פֶּה", "לֹא", "יָצָא.", "דִּכְתִיב", "כִּכְתָבָם."]) ∧
    (reading394 o w false true true = true ↔ o = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

end Talmud.OrderScriptAndTheGreekListener
