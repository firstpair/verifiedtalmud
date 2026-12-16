import VerifiedTalmud.Catalog
/-! 2:4:1. The book requirement rules out the listed alternatives to a scroll regardless of the marking medium. The wiping clause requires erasability in addition to the stated use of ink. -/
namespace Talmud.TheScrollAndErasableWriting
open Catalog

def words : List String := ["משנה:", "וְאֵינוֹ", "כוֹתֵב", "לֹא", "עַל", "הַלּוּחַ", "וְלֹא", "עַל", "הַנְּיָיר", "וְלֹא", "עַל", "הַדִּיפְתְּרָא", "אֶלָּא", "עַל", "הַמְגִילָּה", "שֶׁנֶּאֱמַר", "בַּסֵּפֶר.", "אֵינוֹ", "כוֹתֵב", "לֹא", "בַקּוֹמוֹס", "וְלֹא", "בַקַּנְקַלְתּוֹס", "וְלֹא", "בְּכָל", "דָּבָר", "שֶׁהוּא", "רוֹשֵׁם", "אֶלָּא", "בַדְּיוֹ", "שֶׁנֶּאֱמַר", "וּמָחָה", "כְּתָב", "שֶׁיָּכוֹל", "לְהִימָּחוֹת."]

abbrev writing432 (scroll ink erasable : Bool) := scroll && ink && erasable

theorem textualCase (i e : Bool) :
    ((words.drop 12).take 5 = ["אֶלָּא", "עַל", "הַמְגִילָּה", "שֶׁנֶּאֱמַר", "בַּסֵּפֶר."]) ∧
    (writing432 false i e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (i e : Bool) :
    ((words.drop 28).take 7 = ["אֶלָּא", "בַדְּיוֹ", "שֶׁנֶּאֱמַר", "וּמָחָה", "כְּתָב", "שֶׁיָּכוֹל", "לְהִימָּחוֹת."]) ∧
    (writing432 true i e = true ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.TheScrollAndErasableWriting
