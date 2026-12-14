import VerifiedTalmud.Catalog
/-! 7:8:6. The first flag marks one who heard the blasphemy himself, the second one who heard it from a hearer. The second must rend too. The first flag marks hearing from a hearer, the second one further step. Only the three-step case is in question; the paragraph leaves it open. Rebbi Ḥiyya and Rebbi Yasa are not named: Rebbi Ḥiyya of this generation is not identified, and the catalog has no entry for Rebbi Yasa (רבי יסא). -/
namespace Talmud.HearsayAndRending
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "אָמַר", "רִבִּי", "יָסָא", "מַקְשֵׁי.", "תַּנִּינָן.", "הַכָּרוֹז", "יוֹצֵא", "לְפָנָיו.", "אִישׁ", "פְּלוֹנִי", "בֶּן", "אִישׁ", "פְּלוֹנִי", "יוֹצֵא", "לִיסָּקֵל", "עַל", "שֶׁעָבַר", "עֲבֵירָה", "פְלוֹנִית.", "וּפְלוֹנִי", "וּפְלוֹנִי", "עֵדָיו.", "כָּל", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "לוֹ", "זְכוּת", "יָבוֹא", "וִילַמֵּד.", "שָׁמַעְנוּ.", "שׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "צָרִיךְ", "לִקְרוֹעַ.", "שְׁמָעִינָן.", "שׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "וְשׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "צָרִיךְ", "לִקְרוֹעַ."]

abbrev mustRend (heardDirectly fromHearer : Bool) := heardDirectly || fromHearer
abbrev asked (fromHearer threeLevels : Bool) := fromHearer && threeLevels

theorem textualCase (d : Bool) :
    ((words.drop 32).take 6 = ["שָׁמַעְנוּ.", "שׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "צָרִיךְ", "לִקְרוֹעַ."]) ∧
    (mustRend d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    ((words.drop 39).take 8 = ["שׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "וְשׁוֹמֵעַ", "מִפִּי", "שׁוֹמֵעַ", "צָרִיךְ", "לִקְרוֹעַ."]) ∧
    (asked true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HearsayAndRending
