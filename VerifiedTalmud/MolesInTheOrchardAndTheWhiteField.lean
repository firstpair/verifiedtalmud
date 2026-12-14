import VerifiedTalmud.Catalog
/-! 1:4:1–4. In an orchard in the normal way, in a white field only with a change; the first Tanna allows the normal way in both. Rabbi Yehuda of the mishna is Rabbi Yehuda bar Ilai. He takes ants from one hill and puts them beside another, and they strangle each other; the flags mark the two steps. The Tanna is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.MolesInTheOrchardAndTheWhiteField
open Catalog

def paragraph1 : List String := ["משנה:", "צָדִין", "אֶת", "הָאֵישׁוּת", "וְאֶת", "הָעַכְבָּרִים", "בִשְׂדֵה", "הָאִילָן", "וּבִשְׂדֵה", "הַלָּבָן", "כְּדַרְכּוֹ", "בַּמּוֹעֵד", "וּבַשְּׁבִיעִית.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בִשְׁדֵה", "הָאִילָן", "כְּדַרְכּוֹ", "וּבִשְׂדֵה", "הַלָּבָן", "שֶׁלֹּא", "כְּדַרְכּוֹ.", "וּמְקָרִין", "אֶת", "הַפִּירְצָה", "בַּמּוֹעֵד", "וּבַשְּׁבִיעִית", "בּוֹנֶה", "כְּדַרְכּוֹ:"]
def paragraph2 : List String := ["הלכה:", "אֵישׁוּת", "זוֹ", "חוּלְדָּה.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "רְאָיָיה", "לַדָּבָר", "זֵיכֶר", "לַדָּבָר.", "נֵפֶל", "אֵשֶׁת", "בַּל", "חָזוּ", "שָׁמֶשׁ."]
def paragraph3 : List String := ["נִיחָא", "בִשְׂדֵה", "הָאִילָן.", "בִּשְׂדֵה", "הַלָּבָן.", "אֶלָּא", "בִשְׂדֵה", "הַלָּבָן", "שֶׁהִיא", "סְמוּכָה", "לִשְׂדֵה", "הָאִילָן."]
def paragraph4 : List String := ["כְּדַרְכּוֹ.", "צָד", "בִּמְצוּדָה.", "שֶׁלֹּא", "כְדַרְכּוֹ.", "תּוֹחֵב", "בַּשְּׁפוּד", "וּמַכֶּה", "בַקַּרְדּוֹם", "וּמְרַדֵּד", "אֶת", "הָאֲדָמָה", "תַחְתֶּיהָ.", "תַּנֵּי.", "מַחֲרִיבִין", "חוֹרְרֵי", "הַנְּמָלִים", "בַּמּוֹעֵד.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "נוֹטֵל", "מֵאֵילּוּ", "וְנוֹתֵן", "בְּצַד", "אֵילּוּ", "וְהֵן", "מְחַנְּקִין", "אֵילּוּ", "אֶת", "אֵילּוּ.", "וְהוּא", "שֶׁתְּהֵא", "אַמַּת", "הַמַּיִם", "עוֹבֶרֶת", "בֵּינֵיהֶן."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev normalWay (orchard : Bool) (sage : Person) : Bool := orchard || !decide (sage = «rabbi-yehudah-b-ilai»)
abbrev antsDestroyed (fromOne besideOther : Bool) : Bool := fromOne && besideOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 80).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 7 = ["בִשְׁדֵה", "הָאִילָן", "כְּדַרְכּוֹ", "וּבִשְׂדֵה", "הַלָּבָן", "שֶׁלֹּא", "כְּדַרְכּוֹ."]) ∧
    (normalWay false «rabbi-yehudah-b-ilai» = false ∧ normalWay true «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 85).take 5 = ["נוֹטֵל", "מֵאֵילּוּ", "וְנוֹתֵן", "בְּצַד", "אֵילּוּ"]) ∧
    (antsDestroyed a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MolesInTheOrchardAndTheWhiteField
