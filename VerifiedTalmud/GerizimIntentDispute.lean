import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:1:13. Rabbi Yehuda objects on intention grounds and Rabbi Yose questions whether such intent is required.
MODEL: Model the intention objection alone with i the contested intent and e other eligibility. Absence of this objection is not an independent ruling on practice.
-/
namespace Talmud.GerizimIntentDispute
open Catalog

def test (v : Person) (i e : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ e ∧ ¬i) ∨ (v=«rabbi-yose-b-chalafta» ∧ e)

def attribution13 : List String := ["תַּנֵּי.", "יִשְׂרָאֵל", "מָל", "אֶת", "הַכּוּתִי", "וְהַכּוּתִי", "אֵינוֹ", "מָל", "אֶת", "יִשְׂרָאֵל", "מִפְּנֵי", "שֶׁהוּא", "מָהוּל", "לְשׁוּם", "הַר", "גְּרִיזִים.", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "אָמַר", "לוֹ", "רִבִּי", "יוֹסֵה.", "וְכִי", "אֵיכָן", "מָצִינוּ", "בַתּוֹרָה", "שֶׁהַמִּילָה", "צְרִיכָה", "כַוָונָה.", "אֶלָּא", "יְהֵא", "מָל", "וְהוֹלֵךְ", "לְשֵׁם", "הַר", "גְּרִיזִים", "עַד", "שֶׁתֵּצֵא", "נַפְשׁוֹ.", "הַמּוֹשֵׁךְ", "לֹא", "יִמּוֹל", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "סַכָּנָה.", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "אָמַר", "לוֹ", "רִבִּי", "יוֹסֵי.", "הַרְבֶּה", "מְשׁוּכִין", "הָיוּ", "בִימֵי", "בֶּן", "כּוֹזִבָּא", "וְכוּלָּן", "מָלוּ", "וְחָיוּ", "וְהוֹלִידוּ", "בָנִים", "וּבָנוֹת.", "הַמּוֹשֵׁךְ", "וְהַנּוֹלָד", "מָהוּל", "וְהַמָּל", "עַד", "שֶׁלֹּא", "נִתְגַּיֵיר", "צָרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "לֹא", "נֶחְלְקוּ", "בֵית", "שַׁמַּי", "וּבֵית", "הִלֵּל", "עַל", "שֶׁנּוֹלָד", "מָהוּל", "שֶׁצָּרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית", "מִפְּנֵי", "שֶׁהִיא", "עָרְלָה", "כְבוּשָׁה.", "עַל", "מַה", "נֶחְלְקוּ.", "עַל", "גֵּר", "שֶׁנִּתְגַּיֵיר", "מָהוּל.", "שֶׁבֵּית", "שַׁמַּי", "אוֹמְרִים.", "צָרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "אֵין", "צָרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רַב", "וְאָמַר.", "מָן", "הָא", "דְתַנֵּי.", "מִפְּנֵי", "שֶׁהִיא", "עָרְלָה", "כְבוּשָׁה.", "הָדָא", "אָמְרָה.", "עָרֵל", "בָּרוּר", "הוּא", "וְדוֹחִין", "עָלָיו", "אֶת", "הַשַּׁבָּת.", "רִבִּי", "אַבָּהוּ", "אָמַר.", "אֵין", "דּוֹחִין", "עָלָיו", "אֶת", "הַשַּׁבָּת", "וְצָרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית.", "רַב", "אָדָא", "בַּר", "אַחֲוָוא", "אִתְיְלִיד", "לֵיהּ", "חַד", "בַּר", "נַשׁ", "כֵּן.", "מִימִסְמֵס", "בֵּהּ", "מִית.", "אָמַר", "רִבִּי", "אָבִין", "נַעֲשֶׂה", "כְּרוּת", "שָׁפְכָה", "וְנִתְעַנֵּה", "עָלָיו", "שֶׁיָּמוּת.", "רַבָּנִין", "דְקַיסָרִין", "אָמְרִין", "נַעֲשֶׂה", "פְצוּעַ", "דַּכָּא", "וְנִתְעַנֵּה", "עָלָיו", "שֶׁיָּמוּת."]

def participant (p : Person) : Bool :=
  if p = «bar-kokhba» then decide ((attribution13.drop 58).take 2 = ["בֶּן", "כּוֹזִבָּא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution13.drop 79).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]) else
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution13.drop 125).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-oshaya» then decide ((attribution13.drop 130).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rav» then decide ((attribution13.drop 137).take 2 = ["קוֹמֵי", "רַב"]) else
  if p = «rabbi-abahu» then decide ((attribution13.drop 156).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rav-adda-b-achvah» then decide ((attribution13.drop 169).take 4 = ["רַב", "אָדָא", "בַּר", "אַחֲוָוא"]) else
  if p = «rabbi-avin-unspecified» then decide ((attribution13.drop 183).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem criterion (i e : Prop) :
    (participant «bar-kokhba» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    (test «rabbi-yose-b-chalafta» i e ∧ ¬test «rabbi-yehudah-b-ilai» i e ↔ e ∧ i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (i e : Prop) (q : test «rabbi-yose-b-chalafta» i e) :
    (participant «bar-kokhba» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    ((test «rabbi-yehudah-b-ilai» i e ↔ ¬test «rabbi-yehudah-b-ilai» (¬i) e) ∧ test «rabbi-yose-b-chalafta» (¬i) e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.GerizimIntentDispute
