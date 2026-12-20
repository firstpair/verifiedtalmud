import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:3:21, 8:3:22. Compare the checked flask with the particular incident before Rabbi, to which Mana limits his objection. Model a disturbance of this flask separately from the mere possibility raised by the story. Vary admixture and exposure independently. Yirmeya mentions admixture. The aligned reading understands Rav Abba to be transmitting Rav Yehuda on exposure. Compare the grounds stated in the passage alone. -/
namespace Talmud.TheFlaskAndTheMilk
open Catalog

def paragraph21 : List String := ["לָגִין", "שֶׁהִנִּיחוֹ", "בְּשִׁידָּה", "תֵּיבָה", "וּמִגְדָּל", "וּשְׁכָחוֹ", "וְחָזַר", "וּמְצָאוֹ", "אָסוּר.", "בָּדַק", "וְאַחַר", "כָּך", "הִנִּיחוֹ", "מוּתָּר.", "חַד", "עוּבְדָא", "אָתָא", "קוֹמֵי", "רִבִּי", "בְּחַד", "דְּחָמְתֵיהּ", "מְגַלֵּי", "וּמְכַסֵּי.", "אָמַר", "מִפְּנֵי", "רָשָׁע", "זֶה", "נְקַלְקֵל", "אֶת", "הַכִּיסּוּיִן.", "אָמַר", "רִבִּי", "מָנָא", "לֹא", "מִסְתַּבְּרָא", "דְּלֹא", "הַהִיא", "עוּבְדָא", "דְּהַהוּא", "אָסִיר."]
def paragraph22 : List String := ["אָמַר", "רִבִּי", "יִרְמְיָה", "חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "תַעֲרוֹבֶת", "בְּהֵמָה", "טְמֵאָה.", "וְתַנִּינָן", "עוֹמֵד", "הוּא", "גוֹי", "וְחוֹלֵב", "בָּעֶדֶר", "וְיִשְׂרָאֵל", "עוֹמֵד", "עַל", "גַּבָּיו", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "רָבָא", "בְשֵׁם", "רַב", "יְהוּדָה", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "הַגִּילּוּי.", "וְיַעֲמִיד", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "מִפְּנֵי", "הָאֵירֶס", "הָעוֹמֵד", "בֵּין", "הַנְּקָבִים."]
def words : List String := paragraph21 ++ paragraph22

def clearCase (inspected disturbed : Bool) := inspected && !disturbed
def mixReason (mixture : Bool) := mixture
def openReason (exposed : Bool) := exposed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 3 = ["אָתָא", "קוֹמֵי", "רִבִּי"]) else
  if p = «mana-uncovered-flask» then decide ((words.drop 30).take 3 = ["אָמַר", "רִבִּי", "מָנָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 40).take 3 = ["אָמַר", "רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-abba-terumot-milk» then decide ((words.drop 64).take 2 = ["רָבָא", "בְשֵׁם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 66).take 2 = ["רַב", "יְהוּדָה"]) else
  false

theorem anExceptionToCovers (i : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «mana-uncovered-flask» = true ∧
     (words.drop 9).take 5 = ["בָּדַק", "וְאַחַר", "כָּך", "הִנִּיחוֹ", "מוּתָּר."] ∧
     (words.drop 21).take 2 = ["מְגַלֵּי", "וּמְכַסֵּי."] ∧
     (words.drop 30).take 10 = ["אָמַר", "רִבִּי", "מָנָא", "לֹא", "מִסְתַּבְּרָא", "דְּלֹא", "הַהִיא", "עוּבְדָא", "דְּהַהוּא", "אָסִיר."]) ∧
    (clearCase i false ≠ clearCase i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem alternativeGrounds (m e : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-abba-terumot-milk» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 40).take 12 = ["אָמַר", "רִבִּי", "יִרְמְיָה", "חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "תַעֲרוֹבֶת", "בְּהֵמָה", "טְמֵאָה."] ∧
     (words.drop 64).take 4 = ["רָבָא", "בְשֵׁם", "רַב", "יְהוּדָה"] ∧
     (words.drop 75).take 7 = ["חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "הַגִּילּוּי."]) ∧
    (mixReason m ≠ openReason e ↔ (m = true ∧ e = false) ∨ (e = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.TheFlaskAndTheMilk
