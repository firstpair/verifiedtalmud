import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:4:4. Rabbi Yoḥanan attributes the timing distinction to Rabbi Menahem son of Rabbi Yose. The Sages allow remaining after remarriage either way.
MODEL: One witness on each side. Compare only remaining after remarriage and exclude simultaneous events.
-/
namespace Talmud.OpposingWitnessDates
open Catalog

def test (v : Person) (attributed : Person) (marriage objection : Nat) := v=«rabbi-yochanan-b-napacha» ∧ attributed=«rabbi-menahem-b-r-yose» ∧ marriage<objection

def attribution4 : List String := ["עֵד", "אֶחָד", "אוֹמֵר", "כול׳.", "עֵד", "אֶחָד", "אָמַר", "מֵת.", "וְנִישֵּׂאת.", "וּבָא", "אַחֵר", "וְאָמַר.", "לֹא", "מֵת.", "הֲרֵי", "זוֹ", "לֹא", "תֵצֵא.", "מִפְּנֵי", "שֶׁאָמַר", "מִשֶּׁנִּישֵּׂאת.", "הָא", "אִם", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "וְנִישֵּׂאת", "תֵּצֵא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "דִבְרֵי", "רִבִּי", "מְנַחֵם", "בֵּירִבִּי", "יוֹסֵי.", "אֲבָל", "דִּבְרֵי", "חֲכָמִים", "בֵּין", "אָמַר", "מִשֶּׁנִּישֵּׂאת", "בֵּין", "שֶׁאָמַר", "עַד", "שֶׁלֹּא", "נִישֵּׂאת", "לֹא", "תִינָּשֵׂא.", "וְאִם", "נִישֵּׂאת", "לֹא", "תֵצֵא.", "רַב", "נַחמָן", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רַב.", "נִישֵּׂאת", "עַל", "פִּי", "עֵדִים", "שְׁנַיִם", "אֲפִילוּ", "אָתוֹן.", "אָמְרִין", "לֵהּ.", "לֵית", "אַתְּ", "נוֹ.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בָּעֵי.", "הַגַּע", "עַצְמָךְ", "שֶׁהוּא", "אָדָם", "מְסוּיָים", "כְּגוֹן", "אִימִּי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וְלֵית", "כְּמָן", "בַּר", "נַשּׁ", "דָמֵיי", "לְרִבִּי", "אִמִּי.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "דְרַבָּנִן", "דְּתַמָּן.", "אָמְרִין", "לֵיהּ.", "לֵית", "(אתנו).", "קָם", "אַבָּא", "בַר", "בָּא", "וְלָחַשׁ", "לָהּ", "גַו", "אוּדְנֵהּ.", "אָמַר", "לֵהּ.", "בְּחַיֶּיךָ.", "הַב", "לָהּ", "גֵּט", "מִסָּפֵק.", "קָמוּ", "תַלְמִידוֹי", "דְרַב", "וּמְחוֹנֵיהּ.", "אָמַר.", "עַרְקְתָא", "יְקַד", "וְסַפְסְלָה", "יְקַד.", "שְׁמוּאֵל", "אָמַר.", "תַּמָּן", "הֲוֵינָא", "וְלָא", "עַרְקְתָא", "יָקְדָת", "וְלָא", "סַפְסְלָא", "יָקְדָת", "אֶלָּא", "אַבָּא", "הוּא", "דְלָקָה.", "וְקָם", "לֵהּ.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "אִימִּי.", "אָמַר", "לֵיהּ.", "אִין", "בָּרִיא", "דְהִיא", "שַׁרְיָא", "לָךְ", "אֶלָּא", "תְהֵא", "יוֹדֵעַ", "דִּבְנֵיהּ", "דְּהַהוּא", "גַבְרָא", "מַמְזֵירָא", "קוֹמֵי", "שְׁמַיָיא", "וַהֲוָה", "רִבִּי", "זְעִירָא", "מְקַלֵּס", "לֵיהּ", "דוּ", "מֵקִים", "מִילְּתָא", "עַל", "בְּרָרָה."]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution4.drop 54).take 4 = ["רַב", "נַחמָן", "בַּר", "יַעֲקֹב"]) else
  if p = «rav» then decide ((attribution4.drop 58).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution4.drop 72).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-ammi» then decide ((attribution4.drop 148).take 3 = ["קוֹמֵי", "רִבִּי", "אִימִּי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution4.drop 86).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «avuha-di-shmuel» then decide ((attribution4.drop 107).take 3 = ["אַבָּא", "בַר", "בָּא"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 130).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rav-zera» then decide ((attribution4.drop 168).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem difference (m o : Nat) (h : m≠o) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «avuha-di-shmuel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-zera» = true) ∧
    (¬test «rabbi-yochanan-b-napacha» «rabbi-menahem-b-r-yose» m o ↔ o<m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-menahem-b-r-yose»] at * <;> omega

theorem delay (m o k : Nat) (h : o<m) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «avuha-di-shmuel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-zera» = true) ∧
    (test «rabbi-yochanan-b-napacha» «rabbi-menahem-b-r-yose» m (o+k) ↔ m-o<k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-menahem-b-r-yose»] at * <;> omega

end Talmud.OpposingWitnessDates
