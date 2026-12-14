import VerifiedTalmud.Catalog
/-! 2:3:4. The first flag marks burnt offerings as against peace offerings; the second marks a pause after the word for sacrifices. A pause is the reading Rabbi Shimon ben Lakish assigns to the House of Shammai. Both readings attach the burnt offerings to the next day; they differ only on the peace offerings. -/
namespace Talmud.PauseInTheVerseOfOfferings
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲוָה", "עֲבַר", "קוֹמֵי", "סִדְרָא", "וּשְׁמַע", "קָלְהוֹן", "קְרָיֵי", "הָדֵין", "פְּסוּקָא.", "וַיִּזְבְּחוּ", "לַיי", "זְבָחִים", "וַיַּעֲלוּ", "עוֹלוֹת", "לַיי", "לְמָחֳרַת", "הַיּוֹם", "הַהוּא.", "אָמַר.", "מָאן", "דִּמְפְסִיק", "לֵיהּ", "כְּבֵית", "שַׁמַּי.", "מָאן", "דָּקָרֵא", "כוּלֵּיהּ", "כְּבֵית", "הִלֵּל.", "נִיחָא", "עוֹלוֹת", "לְמָחֳרַת", "הַיּוֹם", "הַהוּא.", "שְׁלָמִים", "לְמָחֳרַת", "הַיּוֹם.", "וְאֵין", "שְׁלָמִים", "בָּאִין", "כְּבֵית", "שַׁמַּי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "דָּוִד", "מֵת", "בָּעֲצֶרֶת.", "וְהָיוּ", "כָל", "יִשְׂרָאֵל", "אוֹנְנִין", "והִקִרִיבוּ", "לְמָחָר."]

abbrev nextDay (burntOffering pause : Bool) := burntOffering || !pause

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 6 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «king-david» then decide ((words.drop 56).take 3 = ["דָּוִד", "מֵת", "בָּעֲצֶרֶת."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 28).take 5 = ["מָאן", "דִּמְפְסִיק", "לֵיהּ", "כְּבֵית", "שַׁמַּי."] ∧
     (words.drop 33).take 5 = ["מָאן", "דָּקָרֵא", "כוּלֵּיהּ", "כְּבֵית", "הִלֵּל."]) ∧
    (nextDay false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 38).take 5 = ["נִיחָא", "עוֹלוֹת", "לְמָחֳרַת", "הַיּוֹם", "הַהוּא."]) ∧
    (nextDay true p = true ∧ (nextDay b false = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.PauseInTheVerseOfOfferings
