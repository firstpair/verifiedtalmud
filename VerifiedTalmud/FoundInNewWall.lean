import VerifiedTalmud.Catalog
/-! 2:4:1. The flag says whether outer half. Owner. -/
namespace Talmud.FoundInNewWall
open Catalog

def words : List String := ["משנה:", "מָצָא", "אַחַר", "הַגַּפָּה", "אוֹ", "אַחַר", "הַגָּדֵר", "גּוֹזָלוֹת", "מְקוּשָּׁרִין", "אוֹ", "בִשְׁבִילִין", "שֶׁבַּשָּׂדוֹת", "הֲרֵי", "זֶה", "לֹא", "יִגַּע", "בָּהֶן.", "מָצָא", "כֶּלִי", "בָּאֲשָׁפוֹת", "אִם", "מְכוּסֶּה", "לֹא", "יִגַּע", "בּוֹ", "וְאִם", "מְגוּלֶּה", "נוֹטֵל", "וּמַכְרִיז.", "מָצָא", "בַגַּל", "וּבְכוֹתֶל", "יָשָׁן", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "מָצָא", "בְכוֹתֶל", "חָדָשׁ", "מֵחֶצְיוֹ", "וּלְחוּץ", "שֶׁלּוֹ", "מֵחֶצְיוֹ", "וְלִפְנִים", "שֶׁל", "בַּעַל", "הַבַּיִת.", "אִם", "הָיָה", "מַשְׂכִּירוֹ", "לַאֲחֵרִים", "אֲפִילוּ", "בְתוֹךְ", "הַבַּיִת", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ."]

abbrev finderKeeps5389 (outerHalf : Bool) : Bool := outerHalf

theorem textualCase  :
    ((words.drop 36).take 6 = ["מָצָא", "בְכוֹתֶל", "חָדָשׁ", "מֵחֶצְיוֹ", "וּלְחוּץ", "שֶׁלּוֹ"]) ∧
    (finderKeeps5389 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 5 = ["מֵחֶצְיוֹ", "וְלִפְנִים", "שֶׁל", "בַּעַל", "הַבַּיִת."]) ∧
    (finderKeeps5389 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundInNewWall
