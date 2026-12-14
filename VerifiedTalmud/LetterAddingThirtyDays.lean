import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:2:19–20. The first flag marks a reason of this kind, the second that it serves only as support for another reason. Alone it does not suffice. The letter dictated to Yoḥanan the scribe adds thirty days. The 354-day ordinary lunar year is a modeling assumption, not stated in the passage. The scene on the Temple Mount identifies Rabban Gamliel the Elder. -/
namespace Talmud.LetterAddingThirtyDays
open Catalog

def paragraph19 : List String := ["אֵין", "מְעַבְּרִין", "לֹא", "מִפְּנֵי", "הַצִּינָּה", "וְלֹא", "מִפְּנֵי", "הַגְּשָׁמִים.", "וְאִם", "עִיבְּרוּהָ", "אֵינָהּ", "מְעוּבֶּרֶת.", "אֵין", "מְעַבְּרִין", "לֹא", "מִפְּנֵי", "הַגְּדָיִים", "וְלֹא", "מִפְּנֵי", "הַגּוֹזָלִין", "וְלֹא", "מִפְּנֵי", "הֶחָלָב.", "וְכוּלָּם", "סַעַד", "לַשָּׁנָה.", "וְאִם", "עִיבְּרוּהָ", "מְעוּבֶּרֶת.", "רִבִּי", "יַנַּאי", "אָמַר", "מִשּׁוּם", "רַבָּן", "גַּמְלִיאֵל", "שֶׁהָיָה", "אוֹמֵר.", "אִימְּרַיָּא", "רַכִּיכִין", "וְגוֹזָלַיָיא", "דַקִּיקִין", "וּשְׁפַר", "בַּאַפּוֹי", "וּבְאַפֵּי", "חֲבֵרַיי", "מוֹסְפָא", "עַל", "שַׁתָּא", "דָא", "תַלְתִּין", "יוֹמִין."]
def paragraph20 : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "יוּדָן.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "וּזְקֵנִים", "שֶׁהָיוּ", "יוֹשְׁבִין", "עַל", "גַּב", "מַעֲלָה", "בְהַר", "הַבַּיִת", "וְיוֹחָנָן", "סוֹפֵר", "הַלָּז", "יוֹשֵׁב", "לִפְנֵיהֶן.", "אָמַר", "לוֹ", "רַבָּן", "גַּמְלִיאֵל.", "כְּתוֹב.", "לַאֲחָנָא", "בְנֵי", "דְרוֹמָא", "עילָּאָה", "לַאֲחָנָא", "בְנֵי", "דְרוֹמָא", "אַרְעַיָיא", "שְׁלַמְכוֹן", "יִסְגֶּא.", "מוֹדַעְנָא", "לְכוֹן", "דְּמָטָא", "זְמַן", "בִּיעוּרָא.", "לַאֲפוּקֵי", "מַעְשְׂרַיָיא", "מֵעוּמְרֵי", "שׁוֹבְלַיָיא.", "וְלַאֲחָנָא", "בְנֵי", "גָלִילָא", "עִילָּאָה", "וּבְנֵי", "גָלִילָא", "אַרְעַיָיה", "שְׁלַמְכוֹן", "יִסְגֶּא.", "מוֹדַעְנָא", "לְכוֹן", "דְּמָטָא", "זְמַן", "בִּיעוּרָא.", "תַּפְקוֹן", "מַעְשְׂרַיָא", "מִמַּעְטָנֵי", "זֵיתַיָּא.", "לַאֲחָנָא", "בְנֵי", "גָּלוּתָא", "דְבָבֶל", "בְּנֵי", "גָּלוּתָא", "דְמָדַי", "בְּנֵי", "גָּלוּתָא", "דְיָוָון", "וּשְׁאָר", "כָּל", "גַּלְוָותָא", "דְיִשְׂרָאֵל", "שְׁלַמְכוֹן", "יִסְגֶּא.", "מוֹדַעְנָא", "לְכוֹן", "דְּאִימְּרַיָּא", "רַכִּיכִין", "וְגוֹזָלַיָא", "דַקִּיקִין", "וְזִימְנָא", "דַאֲבִיבָא", "לָא", "מְטָא", "וּשְׁפַר", "מִילְּתָא", "בַּאַפַּיי", "וּבְאַנְפֵּי", "חֲבֵרַיי", "מוֹסְפָא", "עַל", "שַׁתָּא", "דָא", "תַלְתִּין", "יוֹמִין."]

def words : List String := paragraph19 ++ paragraph20
abbrev validReason (seasonalOnly asSupport : Bool) := !seasonalOnly || asSupport
abbrev yearLength (base added : Nat) : Nat := base + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 29).take 6 = ["רִבִּי", "יַנַּאי", "אָמַר", "מִשּׁוּם", "רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 56).take 3 = ["בְרַבָּן", "גַּמְלִיאֵל", "וּזְקֵנִים"]) else
  if p = «yohanan-the-scribe» then decide ((words.drop 66).take 3 = ["וְיוֹחָנָן", "סוֹפֵר", "הַלָּז"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «yohanan-the-scribe» = true ∧
     (words.drop 23).take 3 = ["וְכוּלָּם", "סַעַד", "לַשָּׁנָה."]) ∧
    (validReason true false = false ∧ validReason true true = true ∧ validReason false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     inPassage «yohanan-the-scribe» = true ∧
     (words.drop 135).take 4 = ["וְזִימְנָא", "דַאֲבִיבָא", "לָא", "מְטָא"]) ∧
    (n = yearLength 354 30 → n = 384) := by
  refine ⟨by decide, ?_⟩
  unfold yearLength
  omega

end Talmud.LetterAddingThirtyDays
