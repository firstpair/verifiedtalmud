import VerifiedTalmud.Catalog
/-! 2:10:5. The chapter asks about adults reporting childhood memories. Here the two reports concern a wife and children. Record the questions without supplying a verdict. Allow independent answers pending further evidence. Vary the answer about the children while fixing the answer about the wife. -/
namespace Talmud.ReportsFromTheFigGatherers
open Catalog

def words : List String := ["מָהוּ", "שֶׁיְּהוּ", "נֶאֱמָנִין", "לוֹמַר.", "יוֹצְאִין", "הָיוּ", "לְלַקֵּט", "בְּפָגֵי", "שְׁבִיעִית", "וְשָׁמַעְנוּ", "פְלוֹנִי", "מְמַלֵּל", "עַל", "פְּלוֹנִית", "אִשְׁתּוֹ.", "אִשָּׁה", "פְלֹנִית", "מְמַלֶּלֶת", "עַל", "בְּנֶיהָ."]

inductive Report1786 where | wife | children deriving DecidableEq
abbrev asked1786 := [Report1786.wife, Report1786.children]

theorem textualCase (r : Report1786) :
    ((words.drop 0).take 4 = ["מָהוּ", "שֶׁיְּהוּ", "נֶאֱמָנִין", "לוֹמַר."] ∧
     (words.drop 9).take 6 = ["וְשָׁמַעְנוּ", "פְלוֹנִי", "מְמַלֵּל", "עַל", "פְּלוֹנִית", "אִשְׁתּוֹ."] ∧
     (words.drop 15).take 5 = ["אִשָּׁה", "פְלֹנִית", "מְמַלֶּלֶת", "עַל", "בְּנֶיהָ."]) ∧
    (r ∈ asked1786 ∧ asked1786.Nodup) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    ((words.drop 0).take 4 = ["מָהוּ", "שֶׁיְּהוּ", "נֶאֱמָנִין", "לוֹמַר."] ∧
     (words.drop 15).take 5 = ["אִשָּׁה", "פְלֹנִית", "מְמַלֶּלֶת", "עַל", "בְּנֶיהָ."]) ∧
    ((w,true) ≠ (w,false) ∧ (w,true).1 = (w,false).1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReportsFromTheFigGatherers
