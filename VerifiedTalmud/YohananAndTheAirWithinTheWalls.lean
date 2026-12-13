import VerifiedTalmud.Catalog
/-! 11:1:3. Compare the reported roof condition for a transfer on Shabbat with entry into the enclosed airspace for delivery of a divorce document. In the model only entry without a roof or actual rest separates the tests. Requiring actual rest instead of permitting constructive rest makes a difference exactly for an object entering a roofed enclosure without coming to rest. -/
namespace Talmud.YohananAndTheAirWithinTheWalls
open Catalog

def words : List String := ["וְלֹא", "שַׁנְיָיא", "בֵין", "עַל", "דַּעְתֵּיהּ", "בֵּין", "עַל", "דַּעְתְּהוֹן", "דְּרַבָּנִן.", "וְהוּא", "שֶׁנָּחָה", "מֵרְשׁוּת", "הָרַבִּים", "לִרְשׁוּת", "הַיָּחִיד.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי.", "אֲפִילוּ", "לֹא", "נָחָה.", "עַל", "דַּעְתְּהוֹן", "דְּרַבָּנִן.", "וְהוּא", "שֶׁנָּחָה.", "דְּאָמַר", "רִבִּי", "בָּא", "בַּר", "חוּנָה", "בְשֵׁם", "רַב.", "לֹא", "חִיֵיב", "רִבִּי", "אֶלָּא", "עַל", "יְדֵי", "רְשׁוּת", "הַיָּחִיד", "מְקוּרָה.", "מִילְּתֵיהּ", "דְּרִבִּי", "יוֹחָנָן", "אָמְרָה.", "אֲפִילוּ", "אֵינָהּ", "מְקוּרָה.", "דָּאָמַר", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וְהוּא", "שֶׁתֵּרֵד", "לָאֲוֵיר", "מְחִיצוֹת.", "רִבִּי", "אִימִּי", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "מַתְנִיתָא", "דְרִבִּי.", "דְּרִבִּי", "עֲבַד", "אֲוֵיר", "מְחִיצוֹת", "כְּמַמָּשָׁן.", "אָמַר", "לֵיהּ.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "הָכָא", "בְגִיטִּין.", "וִיתִיבִינֵיהּ.", "רִבִּי", "אוֹמֵר.", "מְקוּרָה.", "וְאַתְּ", "אָמְרָת.", "אֵינוֹ", "מְקוּרָה.", "מַה", "בֵין", "גִּיטִּין", "מַה", "בֵין", "שַׁבָּת.", "אָמַר", "רִבִּי", "אִילָּא.", "בְּשַׁבָּת", "כָּתוּב", "לֹא", "תַעֲשֶׂה", "כָל", "מְלָאכָה.", "וְנַעֲשִׂית", "הִיא", "מֵאֵילֶיהָ.", "בְּרַם", "הָכָא", "הַתּוֹרָה", "אָמְרָה", "וְנָתַן", "בְּיָדָהּ.", "בִּרְשׁוּתָהּ."]

def sabbath (entered roof rest : Bool) := entered && (rest || roof)
def delivered (entered : Bool) := entered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 53).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rav» then decide ((words.drop 31).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabi» then decide ((words.drop 34).take 2 = ["חִיֵיב", "רִבִּי"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 94).take 2 = ["רִבִּי", "אִילָּא."]) else
  false

theorem textualCase (e r a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 33).take 9 = ["לֹא", "חִיֵיב", "רִבִּי", "אֶלָּא", "עַל", "יְדֵי", "רְשׁוּת", "הַיָּחִיד", "מְקוּרָה."] ∧
     (words.drop 55).take 4 = ["וְהוּא", "שֶׁתֵּרֵד", "לָאֲוֵיר", "מְחִיצוֹת."] ∧
     (words.drop 77).take 2 = ["הָכָא", "בְגִיטִּין."]) ∧
    (delivered e ≠ sabbath e r a ↔ e = true ∧ r = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> cases a <;> decide

theorem consequence (e r a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 21).take 5 = ["עַל", "דַּעְתְּהוֹן", "דְּרַבָּנִן.", "וְהוּא", "שֶׁנָּחָה."] ∧
     (words.drop 105).take 7 = ["בְּרַם", "הָכָא", "הַתּוֹרָה", "אָמְרָה", "וְנָתַן", "בְּיָדָהּ.", "בִּרְשׁוּתָהּ."]) ∧
    (sabbath e r a ≠ (e && a) ↔ e = true ∧ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> cases a <;> decide

end Talmud.YohananAndTheAirWithinTheWalls
