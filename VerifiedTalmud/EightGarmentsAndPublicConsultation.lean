import VerifiedTalmud.Catalog
/-! 7:3:1. Each garment is a single token here. The four items added to the ordinary vestments form a list of eight distinct garments. The remaining ground for consulting the Urim and Tummim is responsibility for public needs. -/
namespace Talmud.EightGarmentsAndPublicConsultation
open Catalog

def words : List String := ["משנה:", "כֹּהֵן", "גָּדוֹל", "מְשַׁמֵּשׁ", "בִּשְׁמוֹנָה", "כֵלִים", "וְהַהֶדְיוֹט", "בְּאַרְבָּעָה.", "בִּכְתֹנֶת", "וּמִכְנָסַיִים", "מִצְנֶפֶת", "וְאַבְנֵט.", "מוֹסִיף", "עָלָיו", "כֹּהֵן", "גָּדוֹל", "חוֹשֶׁן", "וְאֵפוֹד", "וּמְעִיל", "וָצִיץ.", "בְּאֵלוּ", "נִשְׁאָלִין", "בְּאוּרִים", "וְתוֹמִּים", "וְאֵין", "נִשְׁאָלִין", "בָּהֶן", "לְהֶדְיוֹט", "אֶלָּא", "לַמֶּלֶךְ", "וּלְבֵית", "דִּין", "וּלְמִי", "שֶׁצּוֹרֶךְ", "הַצִּיבּור", "בּוֹ:"]

abbrev common449 := (words.drop 8).take 4
abbrev extra449 := (words.drop 16).take 4
abbrev consult449 (king court publicNeed : Bool) := king || court || publicNeed

theorem textualCase  :
    ((words.drop 8).take 4 = ["בִּכְתֹנֶת", "וּמִכְנָסַיִים", "מִצְנֶפֶת", "וְאַבְנֵט."] ∧
     (words.drop 16).take 4 = ["חוֹשֶׁן", "וְאֵפוֹד", "וּמְעִיל", "וָצִיץ."]) ∧
    (common449.length = 4 ∧ (common449 ++ extra449).length = 8 ∧ (common449 ++ extra449).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 28).take 8 = ["אֶלָּא", "לַמֶּלֶךְ", "וּלְבֵית", "דִּין", "וּלְמִי", "שֶׁצּוֹרֶךְ", "הַצִּיבּור", "בּוֹ:"]) ∧
    (consult449 false false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EightGarmentsAndPublicConsultation
