import VerifiedTalmud.Catalog
/-! 7:1:8. The first flag marks leading the public, the second leading them to eat what looks like sancta outside the Temple; together they call for a ban. Rebbi Yose of the baraita is the Tanna Rabbi Yose (ben Ḥalafta). The Sages said they would have banned him were he not Todos; Rebbi Ḥananiah explains that he supported the scholars. The second flag of banned marks that support; Rebbi Ḥananiah himself is not linked, as the catalog has several of that name. -/
namespace Talmud.HelmetedKidsOfTodosOfRome
open Catalog

def words : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "יסֵה.", "תּוּדֵוֹס", "אִישׁ", "רּוֹמִי", "הִנְהִיג", "אֶת", "אַנְשֵׁי", "רוֹמִי", "שֶׁיְּהוּ", "אוֹכְלִין", "גְּדָיִים", "מְקוּלָּסִין", "בְּלֵילֵי", "פְסָחִים.", "שָׁלְחוּ", "חֲכָמִים", "וְאָמְרוּ", "לוֹ.", "אִילוּלֵא", "שֶׁאַתּ", "תֵּווּדַס", "לֹא", "הָיִינוּ", "מְנַדִּין", "אוֹתָךְ.", "מָהוּ", "תֵּווּדַס.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "דַּהֲוָה", "מְשֵׁלֵּחַ", "פַּרְנָסַתְהוֹן", "דְּרַבָּנִין.", "לֹא", "נִמְצֵאתָ", "מֵבִיא", "אֶת", "הָרַבְּים", "לִידֵי", "אֲכִילַת", "קֳדָשִׁים", "בַּחוץ.", "שֶׁכָּל", "הַמֵּבִיא", "אֶת", "הָרַבְּים", "לִידֵי", "אֲכִילַת", "קֳדָשִׁים", "בַּחוץ", "צָרִיךְ", "נִידּוּי."]

abbrev deservesBan (leadsPublic sanctaOutside : Bool) : Bool := leadsPublic && sanctaOutside
abbrev banned (p : Person) (deserves supportsScholars : Bool) : Bool := deserves && !(p = «todos» && supportsScholars)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יסֵה."]) else
  if p = «todos» then decide ((words.drop 4).take 3 = ["תּוּדֵוֹס", "אִישׁ", "רּוֹמִי"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «todos» = true ∧
     (words.drop 46).take 10 = ["שֶׁכָּל", "הַמֵּבִיא", "אֶת", "הָרַבְּים", "לִידֵי", "אֲכִילַת", "קֳדָשִׁים", "בַּחוץ", "צָרִיךְ", "נִידּוּי."]) ∧
    (deservesBan l s = true ↔ (l = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «todos» = true ∧
     (words.drop 21).take 7 = ["אִילוּלֵא", "שֶׁאַתּ", "תֵּווּדַס", "לֹא", "הָיִינוּ", "מְנַדִּין", "אוֹתָךְ."]) ∧
    (banned «todos» true true = false ∧ banned «todos» true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HelmetedKidsOfTodosOfRome
