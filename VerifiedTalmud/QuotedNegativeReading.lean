import VerifiedTalmud.Catalog
/-! 5:1:8. The episode involving Bar Pedaiah’s father concerns Rabbi Yehuda’s reading. Model the positive requirement and the additional prohibition separately. -/
namespace Talmud.QuotedNegativeReading
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה", "בְּשִׁיטַּת", "אָבִיו.", "הִקְדִּישׁ", "תְּמִימִים", "לְבֶדֶק", "הַבַּיִת", "עוֹבֵר", "בַּעֲשֵׂה.", "מְנַיִין", "בְּלֹא", "תַעֲשֶׂה.", "תַּלְמוּד", "לוֹמַר", "וִיְדַבֵּר", "יי", "אֶל", "מֹשֶׁה", "לֵאמוֹר.", "לָאו", "אָמוּר.", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "רִבִּי", "הֲוָה", "יְתִיב", "מַתְנֵי", "בְפָרָשַׁת", "אֵין", "מֵמִירִין", "בִּבְכוֹר", "וְחוֹלִין", "אָבוֹי", "דְּבַר", "פְּדָיָיה.", "חַמְתֵּיהּ", "רִבִּי.", "אָמַר.", "אֲנָא", "יְדַע", "מָה", "אֲנָא", "אֲמַר", "כְּדוֹן", "אֲנָא", "מֵימַר", "וַיְדַבֵּר", "יי", "אֶל", "מֹשֶׁה", "לֵּאמוֹר.", "לֹא", "יֵימַר", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "וּכְתִיב", "כֵּן.", "דָּמַר", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "גּוֹרְעִין", "לִדְרוֹשׁ", "מִתְּחִילַּת", "הַפָּרָשָׁה", "לְסוֹפָהּ.", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "וַאֲפִילוּ", "בְאֶמְצַע", "הַתֵּיבָה.", "וְיָצַקְתָּ", "עָלֶיהָ", "שֶׁמֶן", "מִנְחָה", "הִיא.", "וְיָצַקְתָּ", "מִשֶׁמֶן", "מִשחָה.", "לְרַבּוֹת", "כָּל", "הַמְנָחוֹת", "לִיצִיקָה."]

def violated (positive negative : Bool) := (if positive then 1 else 0) + (if negative then 1 else 0 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «bar-pedaiahs-father» then decide ((words.drop 36).take 3 = ["אָבוֹי", "דְּבַר", "פְּדָיָיה."]) else
  if p = «rabi» then decide ((words.drop 39).take 2 = ["חַמְתֵּיהּ", "רִבִּי."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["דִּבְרֵי", "רִבִּי", "יוּדָה."]) else
  false

theorem additional (neg : Bool) :
    (inPassage «bar-pedaiahs-father» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 2 = ["עוֹבֵר", "בַּעֲשֵׂה."] ∧
     (words.drop 12).take 3 = ["מְנַיִין", "בְּלֹא", "תַעֲשֶׂה."] ∧
     (words.drop 22).take 2 = ["לָאו", "אָמוּר."]) ∧
    (violated true neg = 2 ↔ neg = true) := by
  refine ⟨by decide, ?_⟩
  cases neg <;> decide

theorem distinction  :
    (inPassage «bar-pedaiahs-father» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 5 = ["וִיְדַבֵּר", "יי", "אֶל", "מֹשֶׁה", "לֵאמוֹר."] ∧
     (words.drop 55).take 5 = ["לֹא", "יֵימַר", "דִּבְרֵי", "רִבִּי", "יוּדָה."]) ∧
    (violated true false = violated false true ∧ violated true true ≠ violated true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuotedNegativeReading
