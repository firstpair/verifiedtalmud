import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7:3:12. The first flag marks something seen as an ox; the second that it is in fact the cluster of grapes, which does not destroy the vineyard. They were sought at once and none was found; the model records only that the cluster is no ox. -/
namespace Talmud.TheOxInRavPeririsVineyard
open Catalog

def words : List String := ["רִבִּי", "אָמַר", "לְרַב", "פְּרִירִי", "[לֵית]", "אַתְּ", "חֲמֵי", "לִי", "הַהִיא", "סְגוּלָה", "דְגַו", "כַּרְמָךְ.", "אֲמַר", "לֵיהּ", "אִין", "נְפַק", "בְּעִי", "מְחִימַיָיא", "לֵיהּ", "עַד", "דְּהוּא", "רָחִיק", "צָּפָה", "בֵּיהּ", "כְּמִין", "תּוֹר", "אֲמַר", "לֵיהּ", "לֵית", "הַדֵּין", "תּוּרָא", "מְחַבֵּל", "כַּרְמָא", "אֲמַר", "לֵיהּ", "הַדֵּין", "תּוּרָא", "דְּאַתְּ", "סְבַר", "הוּא", "סְגוּלָה.", "וּקְרָא", "עֲלוֹי", "עַד", "שֶׁהַמֶּלֶךְ", "בִּמְסִיבּוֹ", "נִרְדִּי", "נָתַן", "רֵיחוֹ.", "בֵּית", "מוּקְדְּשָׁא", "חָרִיב", "וְאַתְּ", "קָאִית", "בְּקַשְׁיוּתָךְ.", "מִיַּד", "אִיתְבְּעוּן", "וְלָא", "אַשְׁכָּח."]

abbrev harmsVineyard (looksLikeOx isCluster : Bool) := looksLikeOx && !isCluster

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רִבִּי"]) else
  if p = «rav-periri» then decide ((words.drop 3).take 1 = ["פְּרִירִי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav-periri» = true ∧
     (words.drop 24).take 2 = ["כְּמִין", "תּוֹר"]) ∧
    (harmsVineyard true true = false ∧ harmsVineyard true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-periri» = true ∧
     (words.drop 55).take 4 = ["מִיַּד", "אִיתְבְּעוּן", "וְלָא", "אַשְׁכָּח."]) ∧
    (harmsVineyard false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOxInRavPeririsVineyard
