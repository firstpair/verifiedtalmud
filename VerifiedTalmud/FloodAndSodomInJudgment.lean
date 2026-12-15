import VerifiedTalmud.Catalog
/-! 10:3:1. The flags mark that the case is Sodom (not the generation of the Flood) and that Rebbi Neḥemiah’s view is followed. On the first view only Sodom stands in judgment. Same flags. For him neither stands in judgment. -/
namespace Talmud.FloodAndSodomInJudgment
open Catalog

def words : List String := ["משנה:", "דּוֹר", "הַמַּבּוּל", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "וְאֵין", "עוֹמְדִין", "בַּדִּין", "שֶׁנֶּאֱמַר", "לֹא", "יָדוֹן", "רוּחִי", "בָאָדָם", "לְעוֹלָם.", "אַנְשֵׁי", "סְדוֹם", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "אֲבָל", "עוֹמְדִין", "בַּדִּין.", "רַבִּי", "נְחֶמְיָה", "אוֹמֵר", "אֵילּוּ", "וָאֵילּו", "אֵינָן", "עוֹמְדִין", "בַּדִּין", "שֶׁנֶּאֱמַר", "עַל", "כֵּן", "לֹא", "יָקוּמוּ", "רְשָׁעִים", "בַּמִּשְׁפָּט", "וְחַטָּאִים", "בַּעֲדַת", "צַדִּיקִים.", "עַל", "כֵּן", "לֹא", "יָקוּמוּ", "רְשָׁעִים", "בַּמִּשְׁפָּט", "זֶה", "דּוֹר", "הַמַּבּוּל.", "וְחַטָּאִים", "בַּעֲדַת", "צַדִּיקִים", "אֵלּוּ", "אַנְשֵׁי", "סְדוֹם.", "אָמְרוּ", "לוֹ", "בַּעֲדַת", "צַדִּיקִים", "אֵינָן", "עוֹמְדִין", "אֲבָל", "עוֹמְדִין", "הֵן", "בַּעֲדַת", "רְשָׁעִים."]

abbrev standsJudgment (sodom nehemiahView : Bool) : Bool := sodom && !nehemiahView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 27).take 2 = ["רַבִּי", "נְחֶמְיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 17).take 10 = ["אַנְשֵׁי", "סְדוֹם", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "אֲבָל", "עוֹמְדִין", "בַּדִּין."]) ∧
    (standsJudgment s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 27).take 8 = ["רַבִּי", "נְחֶמְיָה", "אוֹמֵר", "אֵילּוּ", "וָאֵילּו", "אֵינָן", "עוֹמְדִין", "בַּדִּין"]) ∧
    (standsJudgment s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FloodAndSodomInJudgment
