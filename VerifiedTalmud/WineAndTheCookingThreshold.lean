import VerifiedTalmud.Catalog
/-! 2:9:2. Two independent tests for a dish and for returning a pot. -/
namespace Talmud.WineAndTheCookingThreshold
open Catalog

def words : List String := ["הלכה:", "אֵילּו", "מוּתָּרִין", "בַּהֲנָיָיה", "כול׳.", "אָמַר", "רִבִּי", "לָעְזָר.", "הָדָא", "דְאַתְּ", "אָמַר.", "בְּתַבְשִׁיל", "שֶׁאֵין", "דַּרְכּוֹ", "לָתֵת", "לְתוֹכוֹ", "יַיִן", "וָחוֹמֶץ.", "הָא", "דָבָר", "בָּרִיא", "שֶׁנָּתַן", "אָסוּר", "אֲפִילוּ", "בַהֲנָאָה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "יִשְׂרָאֵל", "וְגוֹי", "שֶׁהֵן", "שׁוֹפְתִין", "בִּקְדֵירָה.", "יִשְׂרָאֵל", "שׁוֹפֵת", "וְהַגּוֹי", "מְנָעֵר.", "מִי", "מַחֲזִיר.", "סָבְרִין", "מֵימַר.", "יִשְׂרָאֵל", "מַחֲזִיר.", "אָמַר", "רִבִּי", "בִנְיָמִין", "בַּר", "לִיוַאי.", "וְהוּא", "שֶׁנִּתְבַּשֵּׁל", "כְּמַאֲכָל", "בֶּן", "דְּרוֹסַאי.", "רִבִּי", "יוֹסֵי", "בָעֵי.", "אִם", "בְּשֶׁנִּתְבַּשֵּׁל", "כַּאֲכִילַת", "בֶּן", "דְּרוֹסַאי", "לָמָּה", "לֵיהּ", "יִשְׂרָאֵל", "מַחֲזִיר.", "אֲפִילוּ", "הַגּוֹי", "מַחֲזִיר."]

def presumption (usual known : Bool) := !usual && !known
def returns (yose threshold israelite : Bool) := threshold && (yose || israelite)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רִבִּי", "לָעְזָר."]) else
  if p = «rebbi-benjamin-b-levi» then decide ((words.drop 50).take 4 = ["רִבִּי", "בִנְיָמִין", "בַּר", "לִיוַאי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 59).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem knowledge (u k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 7 = ["בְּתַבְשִׁיל", "שֶׁאֵין", "דַּרְכּוֹ", "לָתֵת", "לְתוֹכוֹ", "יַיִן", "וָחוֹמֶץ."] ∧
     (words.drop 18).take 7 = ["הָא", "דָבָר", "בָּרִיא", "שֶׁנָּתַן", "אָסוּר", "אֲפִילוּ", "בַהֲנָאָה."]) ∧
    (presumption u false ≠ presumption u k ↔ u = false ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem returner (t i : Bool) :
    (inPassage «rebbi-benjamin-b-levi» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 54).take 5 = ["וְהוּא", "שֶׁנִּתְבַּשֵּׁל", "כְּמַאֲכָל", "בֶּן", "דְּרוֹסַאי."] ∧
     (words.drop 67).take 7 = ["לָמָּה", "לֵיהּ", "יִשְׂרָאֵל", "מַחֲזִיר.", "אֲפִילוּ", "הַגּוֹי", "מַחֲזִיר."]) ∧
    (returns true t i ≠ returns false t i ↔ t = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

end Talmud.WineAndTheCookingThreshold
