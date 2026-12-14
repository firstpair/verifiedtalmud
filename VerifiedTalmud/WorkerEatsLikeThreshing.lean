import VerifiedTalmud.Catalog
/-! 7:2:5. The three flags are the three features of threshing the paragraph lists: produce grown from the soil, work not yet complete, and before the obligation of tithes. Milk fails the first. Kneading and baking come after the obligation of tithes, so the third feature fails; threshing has all three. -/
namespace Talmud.WorkerEatsLikeThreshing
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָן", "אוֹמֵר", "דַּיִישׁ.", "מַה", "דַּיִישׁ", "מְיוּחָד", "דָּבָר", "שֶׁגִּידּוּלֵי", "קַרְקַע.", "יָצָא", "הַחוֹלֵב", "הַמְגַבֵּן", "הַמְחַבֵּץ", "שֶׁאֵין", "גִּידּוּלֵי", "קַרְקַע.", "מַה", "דַּיִישׁ", "מְיוּחָד", "דָּבָר", "שֶׁלֹֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ.", "יָצָא", "הַיַּיִן", "מִשֶׁיִּקְפֶּה", "[וְהַשֶּׁמֶן]", "מִשֶׁיָרַד", "לָעוּקָה", "הַבּוֹדֵל", "בַּתְּמָרִים", "וְהַמְפָרֵד", "בַּגְּרוֹגֵרוֹת", "דָּבָר", "שֶׁנִּגְמְרָה", "מְלַאכְתּוֹ.", "מַה", "דַּיִישׁ", "שֶׁלֹּא", "בָא", "לְזִיקַת", "הַמַּעְשְׂרוֹת.", "יָצָא", "הַלָּשׁ", "וְהַמְקַטֵּף", "וְהָאוֹפֶה", "שֶׁבָּא", "לְזִיקַת", "מַעְשְׂרוֹת."]

abbrev workerMayEat (fromSoil unfinished beforeTithe : Bool) : Bool := fromSoil && unfinished && beforeTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 0).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָן", "אוֹמֵר"]) else
  false

theorem textualCase (u b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 6 = ["יָצָא", "הַחוֹלֵב", "הַמְגַבֵּן", "הַמְחַבֵּץ", "שֶׁאֵין", "גִּידּוּלֵי"]) ∧
    (workerMayEat false u b = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

theorem consequence (g u : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 45).take 6 = ["יָצָא", "הַלָּשׁ", "וְהַמְקַטֵּף", "וְהָאוֹפֶה", "שֶׁבָּא", "לְזִיקַת"]) ∧
    (workerMayEat g u false = false ∧ workerMayEat true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases u <;> decide

end Talmud.WorkerEatsLikeThreshing
