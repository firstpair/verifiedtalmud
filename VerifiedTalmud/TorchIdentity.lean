import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TorchIdentity
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:6:4.
MODELING: Only the ordinary immediacy test in Johanan’s discussion of the lost writ. Count relevant passers without resolving exceptions for special marks or who qualifies. -/

def immediate (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ n<3

def attribution2 : List String := ["הלכה:", "מְעִידִין", "לְאוֹר", "הַנֵּר.", "אָמַר", "רִבִּי", "חֲנִינָא.", "לִימְּדַנִי", "רִבִּי", "יוֹנָתָן.", "וְהֵן", "שֶׁרָאוּ", "בּוּבְיָה", "שֶׁל", "אָדָם.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנִנָא.", "תַּמָּן", "תַּנִינָן.", "מִי", "שֶׁהָיָה", "מוּשְׁלָךְ", "בַבּוֹר", "וְאָמַר", "כָּל", "הַשּׁוֹמֵעַ", "אֶת", "קוֹלִי", "יִכְתּוֹב", "גֵּט", "לְאִשְׁתּוֹ.", "הֲרֵי", "אֵלּוּ", "יִכְתְּבוּ", "וְיִתְּנוּ.", "וָמַר", "רִבִּי", "יוֹנָתָן.", "וְהֵן", "שֶׁרָאוּ", "בּוּבְיָה", "שֶׁל", "אָדָם.", "רִבִּי", "אָחָא", "בַּר", "חֲנִינָה", "חִנְנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָא.", "הָדָה", "דְתֵימַר", "בַּשָּׂדֶה.", "אֲבָל", "בָּעִיר", "אֲפִילוּ", "לֹא", "רָאוּ", "בּוּבְיָה", "שֶּׁל", "אָדָם.", "וְהֵן", "תַּנִּינָן.", "מִי", "שֶׁהָיָה", "מוּשְׁלָךְ", "בַבּוֹר", "וְאָמַר", "כָּל", "מִי", "שֶׁשּׁוֹמֵעַ", "אֶת", "קוֹלִי", "יִכְתּוֹב", "גֵּט", "לְאִשְׁתּוֹ.", "הֲרֵי", "זֶה", "יִכְתְּבוּ", "וְיִתְּנוּ.", "וְאָמַר", "רִבִּי", "יוֹנָתָן.", "וְהוּא", "שֶׁרָאוּ", "בּוּבְיָה", "שֶׁל", "אָדָם.", "אָמַר", "רִבִּי", "אָבוּן.", "הַמַּזִּיקִין", "מְצוּיִין", "בַּבּוֹרוֹת", "כְּדֶרֶךְ", "שֶׁהֵן", "מְצוּיִין", "בַּשָּׂדוֹת."]
def attribution4 : List String := ["תַּמָּן", "תַּנִּינָן.", "הַמֵּבִיא", "גֵט", "וְאָבַד", "מִמֶּנּוּ.", "אִם", "מְצָאוֹ", "עַל", "אָתָר", "כָּשֵׁר.", "וְאִם", "לָאו", "פָּסוּל.", "אֵיזֶהוּ", "עַל", "אָתָר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "כָּל", "שֶׁלֹּא", "עָבְרוּ", "שָׁם", "שְׁלֹשָׁה", "בְנֵי", "אָדָם.", "עָבַר", "גּוֹי", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אַבָא", "בַר", "בַּר", "חָנָה", "אַייתֵי", "גִיטָא", "וָבַד", "מִינֵּיהּ.", "אַשְׁכְּחֵיהּ", "חַד", "סִרְקִיי.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רַבָּנִן", "וְאַכְשְׁרוּן.", "הָדָא", "אָמְרָה", "עָבַר", "גּוֹי", "כָּשֵׁר.", "נֹאמַר.", "סֵימָן", "הָיָה", "לוֹ", "בָהּ.", "לֹא", "כֵן", "תַּנֵּי.", "אֵין", "סֵימָנִין", "בְּגִיטִּין.", "בְּהַהוּא", "דְאָמַר.", "תַּרְתֵּי", "תְּלַת", "שׁוּרִין.", "בְּרַם", "הָכָא", "הֵ״י", "שֶׁבּוֹ", "הָיָה", "נָקוּד.", "רִבִּי", "עֶזְרָא", "בָּעֵי", "קוֹמֵי", "רִבִּי", "מָנָא.", "הָכָא", "לָמָּה", "הוּא", "פָסוּל.", "אֲנִי", "אוֹמֵר.", "אַחֵר", "הָיָה", "שָׁם", "וְהָיָה", "שְׁמוֹ", "כִשְׁמוֹ.", "הַגַּע", "עַצְמָךְ", "שֶׁבָּדְקוּ", "אוֹתוֹ", "מָקוֹם", "וְלֹא", "מָצְאוּ", "שָׁם", "אַחֵר", "שֶׁשְּׁמוֹ", "כִשְׁמוֹ.", "אֶלָּא", "מִשּׁוּם", "חוֹמֶר", "הוּא", "בָּעֲרָיוֹת.", "וְהָא", "תַנִּינָן.", "הָלְכוּ", "וְלֹא", "מָצְאוּ", "שָׁם", "אָדָם", "וְהִשִּׁיאוּ", "אֶת", "אִשְׁתּוֹ.", "הָלְכוּ", "וְלֹא", "הִכִּירוּהוּ", "וְהִשִּׁיאוּ", "אֶת", "אִשְׁתּוֹ.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנַא.", "כֵּן", "אָמַר", "רִבִּי", "שַׁמַּי", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "הָאִישׁ", "הַזֶּה", "שְׁנֵי", "גִיטִּין", "הָיוּ", "בְיָדוֹ.", "אֶחָד", "כָּשֵׁר", "וְאֶחָד", "פָּסוּל.", "אִיבֵּד", "אֶת", "הַכָּשֵׁר", "וְהִשְׁלִיךְ", "אֶת", "הַפָּסוּל.", "בְשָׁעָה", "שֶׁמָּצָא", "אֲנִי", "אוֹמֵר", "הַפָּסוּל", "מָצָא."]

def laterParticipant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution4.drop 134).take 2 = ["רִבִּי", "אָחָא"]) else
  false

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 4).take 3 = ["אָמַר", "רִבִּי", "חֲנִינָא."]) else
  if p = «rav-aha» then decide ((attribution2.drop 15).take 3 = ["רִבִּי", "אָחָא", "בְשֵׁם"]) else
  if p = «aha-bar-hanina-shadow» then decide ((attribution2.drop 46).take 4 = ["רִבִּי", "אָחָא", "בַּר", "חֲנִינָה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 33).take 4 = ["אַבָא", "בַר", "בַּר", "חָנָה"]) else
  if p = «rabbi-ezra» then decide ((attribution4.drop 76).take 2 = ["רִבִּי", "עֶזְרָא"]) else
  if p = «mana-lost-document» then decide ((attribution4.drop 79).take 3 = ["קוֹמֵי", "רִבִּי", "מָנָא."]) else
  if p = «rebbi-shammai» then decide ((attribution4.drop 132).take 2 = ["רִבִּי", "שַׁמַּי"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution4.drop 137).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  false

theorem edge (n : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «mana-lost-document» = true ∧
     participant «rebbi-shammai» = true ∧
     laterParticipant «rav-aha» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    (immediate «rabbi-yochanan-b-napacha» n ∧ ¬immediate «rabbi-yochanan-b-napacha» (n+1) ↔ n=2) := by
  refine ⟨by decide, ?_⟩
  unfold immediate at *
  grind

theorem total (x y : Nat) (a : immediate «rabbi-yochanan-b-napacha» x) (b : immediate «rabbi-yochanan-b-napacha» y) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «mana-lost-document» = true ∧
     participant «rebbi-shammai» = true ∧
     laterParticipant «rav-aha» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    (¬immediate «rabbi-yochanan-b-napacha» (x+y) ↔ x+y=3 ∨ x+y=4) := by
  refine ⟨by decide, ?_⟩
  unfold immediate at *
  grind

/- SOURCE: Jerusalem Talmud Yevamot 16:6:1–2.
MODELING: Jonathan’s key records the unqualified name only, without assuming a period. Compare the town qualification with Abun’s response treating a cistern like a field. Assume a town or a field and test only whether lack of a human shadow is an obstacle. -/

def blocked (p : Person) (town pit shadow : Prop) :=
 ¬shadow ∧ ((p=«rabbi-yonatan») ∨ (p=«rabbi-abun-jerusalem» ∧ (¬town ∨ pit)))

theorem exceptionScope (t c s : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-aha» = true ∧
     participant «aha-bar-hanina-shadow» = true) ∧
    (blocked «rabbi-yonatan» t c s ∧ ¬blocked «rabbi-abun-jerusalem» t c s ↔ t ∧ ¬c ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-abun-jerusalem» ≠ «rabbi-yonatan» := by decide
  unfold blocked; grind

theorem pitException (t c s : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-aha» = true ∧
     participant «aha-bar-hanina-shadow» = true) ∧
    (blocked «rabbi-abun-jerusalem» t c s ∧ ¬(¬t ∧ ¬s) ↔ t ∧ c ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-abun-jerusalem» ≠ «rabbi-yonatan» := by decide
  unfold blocked; grind

end Talmud.TorchIdentity
