import VerifiedTalmud.Catalog
/-! 9:4:4. Among the three dangers named, only harm from hot water appears in both versions under Rabbi Abahu’s distinction. A single petition identifies heating status precisely when it concerns fire or collapse. The separate dispensation from standing does not enter this test. -/
namespace Talmud.AbahuAndTheHeatedBathhouse
open Catalog

def words : List String := ["נִכְנַס", "לְמֶרְחָץ", "מִתְפַּלֵּל", "שְׁתַּיִם", "אַחַת", "בִּכְנִיסָתוֹ", "וְאַחַת", "בִּיצִיאָתוֹ.", "בִּכְנִיסָתוֹ", "אוֹמֵר", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "שֶׁתַּצִּילֵנִי", "מִשְּׂרֵיפַת", "הָאֵשׁ", "וּמֵהֵיזֶק", "הַחַמִּין", "וּמִן", "הַמַּפּוֹלֶת.", "וְאַל", "יֶאֱרַע", "דָּבָר", "בְּנַפְשִׁי.", "וְאִם", "יֶאֱרַע", "תְּהֵא", "מִיתָתִי", "כַּפָּרָה", "עַל", "כָּל", "עֲוֹנוֹתָי", "וְתַצִּילֵנִי", "מִזּוֹ", "וּמִכְּיוֹצֵא", "בוֹ", "לֶעָתִיד", "לָבוֹא.", "כְּשֶׁהוּא", "יוֹצֵא", "אוֹמֵר", "מוֹדֶה", "אֲנִי", "לְפָנֶיךָ", "יי", "אֱלֹהַי", "שֶׁהִצַּלְתָּנִי", "מִן", "הָאוֹר.", "אָמַר", "רִבִּי", "אַבָּהוּ", "הָדָא", "דְאַתְּ", "אָמַר", "בְמֶרְחָץ", "שֶׁהִיא", "נִיסּוֹקֶת.", "אֲבָל", "בְּמֶרְחָץ", "שֶׁאֵינָהּ", "נִיסּוֹקֶת", "אֵינוֹ", "אוֹמֵר", "אֶלָּא", "מֵהֵיזֶק", "חַמִּין", "בִּלְבַד.", "רִבִּי", "חִלְקִיָּה", "וְרִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "תְּפִילַּת", "הַמֶּרְחָץ", "אֵינָהּ", "טְעוּנָה", "עֲמִידָה."]

inductive Hazard where
 | fire | water | collapse
 deriving DecidableEq
def prayer (heated : Bool) : List Hazard := if heated then [.fire,.water,.collapse] else [.water]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 52).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 75).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (x : Hazard) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 7 = ["שֶׁתַּצִּילֵנִי", "מִשְּׂרֵיפַת", "הָאֵשׁ", "וּמֵהֵיזֶק", "הַחַמִּין", "וּמִן", "הַמַּפּוֹלֶת."] ∧
     (words.drop 64).take 6 = ["אֵינוֹ", "אוֹמֵר", "אֶלָּא", "מֵהֵיזֶק", "חַמִּין", "בִּלְבַד."]) ∧
    ((x ∈ prayer true ∧ x ∈ prayer false) ↔ x = .water) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Hazard) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 57).take 3 = ["בְמֶרְחָץ", "שֶׁהִיא", "נִיסּוֹקֶת."] ∧
     (words.drop 60).take 4 = ["אֲבָל", "בְּמֶרְחָץ", "שֶׁאֵינָהּ", "נִיסּוֹקֶת"] ∧
     (words.drop 79).take 5 = ["תְּפִילַּת", "הַמֶּרְחָץ", "אֵינָהּ", "טְעוּנָה", "עֲמִידָה."]) ∧
    ((x ∈ prayer true ∧ x ∉ prayer false) ↔ x = .fire ∨ x = .collapse) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.AbahuAndTheHeatedBathhouse
