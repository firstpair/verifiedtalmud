import VerifiedTalmud.Catalog
/-! 4:4:3. The mishna has four mothers checked for a woman of priestly family and one more for a Levite or Israelite. The model counts the generations. The flags mark marrying outside one’s own tribe and the Sages’ fine. Rabbi Yose son of Rabbi Bun: in both cases it is a fine, so that a man cleaves to his tribe and family. -/
namespace Talmud.ExtraGenerationOutsideThePriesthood
open Catalog

def words : List String := ["לְוִיִים", "וְיִשְׂרְאֵלִים", "מוֹסִיפִין", "עָלֶיהָ", "עוֹד", "אַחַת.", "וְלֹא", "נִמְצֵאת", "מַחְמִיר", "בְּיִשְׂרָאֵל", "יוֹתֵר", "מִן", "הַכֹּהֲנִים.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אַחַת", "זוֹ", "וְאַחַת", "זוֹ", "קְנָס", "קָנְסוּ", "חֲכָמִים", "בָּהֶן", "כְּדֵי", "שֶׁיְּהֵא", "אָדָם", "דָּבַק", "בְּשִׁבְטוֹ", "וּבְמִשְׁפַּחְתּוֹ."]

abbrev generations (priestly : Bool) : Nat := if priestly then 4 else 4 + 1
abbrev extraCheck (outsideTribe sagesFine : Bool) := outsideTribe && sagesFine

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 14).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 0).take 5 = ["לְוִיִים", "וְיִשְׂרְאֵלִים", "מוֹסִיפִין", "עָלֶיהָ", "עוֹד"]) ∧
    (generations false = generations true + 1 ∧ generations true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 22).take 4 = ["קְנָס", "קָנְסוּ", "חֲכָמִים", "בָּהֶן"]) ∧
    (extraCheck true true = true ∧ extraCheck false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ExtraGenerationOutsideThePriesthood
