import VerifiedTalmud.Catalog
/-! 3:1:1. In a two-factor model of the eruv examples, changing access affects eligibility only for a qualifying food. It cannot turn water or salt alone into qualifying food. For qualifying food, adding the possibility of protected access changes the result exactly when ordinary access was unavailable and the partition supplies it. -/
namespace Talmud.EruvFoodAndPermittedUsers
open Catalog

def words : List String := ["משנה:", "בַּכֹּל", "מְעָרְבִין", "וּמִשְׁתַּתְּפִין", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "וְהַכֹּל", "נִלְקָח", "בְּכֶסֶף", "מַעֲשֵׂר", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "הַנּוֹדֵר", "מִן", "הַמָּזוֹן", "מוּתָּר", "בַּמַּיִם", "וָמֶּלַח.", "מְעָרְבִין", "לַנָּזִיר", "בַּיַיִן", "וּלְיִשְׂרָאֵל", "בַּתְּרוּמָה.", "סוּמַכוּס", "אוֹמֵר", "אַף", "בַּחוּלִין", "לַכֹּהֵן", "בְּבֵית", "הַפְּרַס.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילוּ", "בֵין", "הַקְּבָרוֹת", "מִפְּנֵי", "שֶׁהוּא", "יָכוֹל", "לַחוֹץ", "וְלוֹכַל:"]

def usable (food access : Bool) := food && access

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 29).take 1 = ["סוּמַכוּס"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["בַּכֹּל", "מְעָרְבִין", "וּמִשְׁתַּתְּפִין", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח."] ∧
     (words.drop 29).take 7 = ["סוּמַכוּס", "אוֹמֵר", "אַף", "בַּחוּלִין", "לַכֹּהֵן", "בְּבֵית", "הַפְּרַס."]) ∧
    (usable f true ≠ usable f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a p : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 11 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילוּ", "בֵין", "הַקְּבָרוֹת", "מִפְּנֵי", "שֶׁהוּא", "יָכוֹל", "לַחוֹץ", "וְלוֹכַל:"]) ∧
    (usable true (a || p) ≠ usable true a ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.EruvFoodAndPermittedUsers
