import VerifiedTalmud.Catalog
/-! 8:3:1–2. The flag says whose view; on the table. On the cushion. -/
namespace Talmud.NapkinOnTableOrCushion
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְקַנֵּחַ", "יָדָיו", "בְּמַפָּה", "וּמֵנִיחָהּ", "עַל", "הַשּׁוּלְחָן.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "עַל", "הַכֶּסֶת."]
def paragraph2 : List String := ["הלכה:", "מַתְנִיתָא", "בְּשׁוּלְחָן", "שֶׁל", "שַׁיִשׁ", "וְשֶׁל", "פְּרָקִים", "שֶׁאֵינוֹ", "מְקַבֵּל", "טוּמְאָה.", "מַה", "טַעַמוֹן", "דְּבֵית", "שַׁמַּאי", "שֶׁלֹּא", "יִטָּמֵאוּ", "מַשְׁקִין", "שֶׁבְּמַפָּה", "מִן", "הַכֶּסֶת", "וְיַחְזְרוּ", "וִיטַמְּאוּ", "אֶת", "יָדָיו."]

def words : List String := paragraph1 ++ paragraph2
abbrev table4081 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 1).take 9 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְקַנֵּחַ", "יָדָיו", "בְּמַפָּה", "וּמֵנִיחָהּ", "עַל", "הַשּׁוּלְחָן."]) ∧
    (table4081 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "עַל", "הַכֶּסֶת."]) ∧
    (table4081 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NapkinOnTableOrCushion
