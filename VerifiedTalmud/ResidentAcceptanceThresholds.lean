import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:8. Assume that accepting all the commandments entails rejecting idolatry. Compare only these prerequisites without treating either as a sufficient admission procedure. Represent the stricter checklist by both conditions. Given rejection, acceptance of all the commandments still determines whether that checklist is met. -/
namespace Talmud.ResidentAcceptanceThresholds
open Catalog

def words : List String := ["עֶבֶד", "תּוֹשָּׁב", "לְעוֹלָם.", "גֵּר", "תּוֹשָׁב", "הֲרֵי", "הוּא", "כְגוֹי", "לְכָל", "דָּבָר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "חִיָיה", "בַּר", "יְהוּדָה", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "גֵּר", "(וְ)תּוֹשָׁב", "מְגַלְגְּלִין", "עִמָּהֶן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אִם", "חָזַר", "בּוֹ", "הֲרֵי", "יָפֶה", "וְאִם", "לָאו", "הֲרֵי", "הוּא", "כְגוֹי", "לְכָל", "דָּבָר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "חִיָיה", "בַּר", "יְהוּדָה", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי.", "גֵּר", "תּוֹשָׁב", "צָרִיךְ", "לְקַבֵּל", "עָלָיו", "עַל", "מְנָת", "שֶׁיְּהֵא", "אוֹכֵל", "נְבֵילוֹת.", "אָמַר", "רִבִּי", "הִילָא", "יֹאמְרוּ", "הַדְּבָרִים", "כִּכְתָבָן.", "מַה", "יֹאמְרוּ", "הַדְּבָרִים", "כִּכְתָבָן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "לֹא", "תֹאכְלוּ", "כָל", "נְבֵילָה", "לַגֵּר", "אֲשֶׁר", "בִּשְׁעָרֶיךָ", "תִּתְּנֶינָּה", "וַאֲכָלָהּ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "גֵּר", "תּוֹשָׁב", "אֵין", "מְקַבְּלִין", "אוֹתָן", "עַד", "שֶׁיְּקַבֵּל", "אֶת", "כֵּל", "הַמִּצְוֹת", "שֶׁכְּתוּבוֹת", "בַּתּוֹרָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "גֵּר", "תּוֹשָׁב", "אֵין", "מְקַבְּלִין", "אוֹתוֹ", "עַד", "שֶׁיִּכְפּוֹר", "בָּעֲבוֹדָה", "זָרָה", "שֶׁלּוֹ.", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי.", "גֵּר", "תּוֹשָׁב", "אֵין", "מְקַבְּלִין", "אוֹתוֹ", "עַד", "שֶׁיִּכְפּוֹר", "בָּעֲבוֹדָה", "זָרָה", "כְגוֹי.", "אָמַר", "רִבִּי", "זְעִירָא.", "מִדִּבְרֵי", "כוּלְּהוֹן", "עַד", "שֶׁיִּכְפּוֹר", "בָּעֲבוֹדָה", "זָרָה", "כְגוֹי.", "דִּלֹ", "כֵן", "מַה", "אֲנָן", "אָמְרִין.", "הוֹאִיל", "וְהוּא", "מְצֻוֶּה", "עַל", "עֲבוֹדָה", "זָרָה", "לֹא", "יְבַטֵּל.", "וְגוֹיִם", "אֵינָן", "מְצוּוִּין", "עַל", "עֲבוֹדָה", "זָרָה", "וּמְבַטְּלִין.", "אָמַר", "רִבִּי", "יוֹסֵה.", "שֶׁלֹּא", "תֹאמַר.", "וְהוּא", "שָׁוֶוה", "לְיִשְׂרָאֵל", "בִּשְׁלֹשָׁה", "דְבָרִים.", "בְּלֹא", "תַעֲשׁוֹק", "וְלֹא", "תוֹנֶה", "וְגוֹלֶה", "כְיִשְׂרָאֵל.", "הוּא", "לֹא", "יְבַטֵּל.", "לְפוּם", "כֵּן", "צָרִךְ", "מֵימַר.", "מְבַטֵּל", "עֲבוֹדָה", "זָרָה", "כְגוֹי.", "מָאן", "תַּנָּא", "בְּלֹא", "יַעֲשׁוֹק.", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "יוּדָה.", "דְּתַנֵּי.", "גֵּר", "תּוֹשָׁב", "הֲרֵי", "בְלֹא", "תַעֲשֶׂה.", "דִּבְרֵי", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "יוּדָה."]

abbrev stricter (allCommands rejects : Bool) := allCommands = true ∧ rejects = true

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 116).take 1 = ["אַשִּׁי."]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 189).take 3 = ["יוֹסֵה", "בֵּירִבִּי", "יוּדָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-samuel-b-hiyya-b-jehudah» then decide ((words.drop 10).take 7 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "חִיָיה", "בַּר", "יְהוּדָה", "בְשֵׁם"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 3 = ["בְשֵׁם", "רִבִּי", "חֲנִינָה."]) else
  if p = «rabi» then decide ((words.drop 46).take 2 = ["בְשֵׁם", "רִבִּי."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 59).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 69).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  if p = «rabbi-abba» then decide ((words.drop 110).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-zera» then decide ((words.drop 128).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 157).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (allC rejects : Bool) :
    (participant «rebbi-samuel-b-hiyya-b-jehudah» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 90).take 7 = ["עַד", "שֶׁיְּקַבֵּל", "אֶת", "כֵּל", "הַמִּצְוֹת", "שֶׁכְּתוּבוֹת", "בַּתּוֹרָה."] ∧
     (words.drop 105).take 5 = ["עַד", "שֶׁיִּכְפּוֹר", "בָּעֲבוֹדָה", "זָרָה", "שֶׁלּוֹ."]) ∧
    ((allC = true → rejects = true) → ((allC = true ↔ rejects = true) ↔ ¬ (allC = false ∧ rejects = true)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases allC <;> cases rejects <;> decide

theorem consequence (allC rejects : Bool) :
    (participant «rebbi-samuel-b-hiyya-b-jehudah» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 110).take 7 = ["רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי."] ∧
     (words.drop 122).take 5 = ["עַד", "שֶׁיִּכְפּוֹר", "בָּעֲבוֹדָה", "זָרָה", "כְגוֹי."]) ∧
    (rejects = true → (stricter allC rejects ↔ allC = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases allC <;> cases rejects <;> decide

end Talmud.ResidentAcceptanceThresholds
