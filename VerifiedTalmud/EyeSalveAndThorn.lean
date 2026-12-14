import VerifiedTalmud.Catalog
/-! 17:2:5. The flags mark use for a bodily remedy, like removing a thorn, and use for preparing food. The answer denies that it is food preparation. -/
namespace Talmud.EyeSalveAndThorn
open Catalog

def words : List String := ["אֶת", "הָרַחַת", "וְאֶת", "הַמַּלְגֵּז", "לָתֵת", "עָלָיו", "לקָּטָן.", "הַכּוּשׁ", "וְהַכַּרְכַּד", "לִתְחוֹב", "בּוֹ.", "אָמַר", "רִבִּי", "סִימוֹן.", "שְׁרָא", "לִי", "רִבִּי", "אַבָּהוּ", "מֵיסַב", "קִילוֹרִית", "בַּשַּׁבָּת.", "רִבִּי", "בָּא", "בַּר", "כֹּהֵן", "בְּשֵׁם", "רַב", "שֵׁשֶׁת.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "מַחַט", "שֶׁל", "יָד", "לִיטּוֹל", "בָּהּ", "אֶת", "הַקּוֹץ.", "דִּלֹכֵן", "מַה", "בֵין", "קוֹץ", "לָזֶה.", "רִבִּי", "בָּא", "בְעָא", "קֹמֵי", "רִבִּי", "מָנָא.", "מָהוּ", "מִיגְבְּלָתָהּ", "בְּיוֹם", "טוֹב.", "אָמַר", "לֵיהּ.", "אֵינוֹ", "אוֹכֵל", "נֶפֶשׁ."]

abbrev mayHandle (remedy foodPrep : Bool) := remedy || foodPrep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 13).take 1 = ["סִימוֹן."]) else
  if p = «rabbi-abahu» then decide ((words.drop 17).take 1 = ["אַבָּהוּ"]) else
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 22).take 3 = ["בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rav-sheshet» then decide ((words.drop 27).take 1 = ["שֵׁשֶׁת."]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 7 = ["מַחַט", "שֶׁל", "יָד", "לִיטּוֹל", "בָּהּ", "אֶת", "הַקּוֹץ."]) ∧
    (mayHandle r f = true ↔ r = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 55).take 3 = ["אֵינוֹ", "אוֹכֵל", "נֶפֶשׁ."]) ∧
    (mayHandle r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EyeSalveAndThorn
