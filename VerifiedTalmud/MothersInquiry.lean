import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Kiddushin 4:4:2. MODELING With a defect of unknown location, count the specified maternal lines checked. Distinguish the first baraita from Rav’s family-practice test. -/
namespace Talmud.MothersInquiry
open Catalog

def stop (p : Person) (examined : Nat) := p = «rabbi-meir» ∧ 4 ≤ examined
def practice (p : Person) (confirmed : Prop) := p = «rav» ∧ confirmed
def attribution2 : List String := ["הלכה:", "הַנּוֹשֵׂא", "אִשָּׁה", "כֹהֶנֶת", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "מֵאִיר", "הִיא.", "דְּתַנֵּי.", "אֵי", "זוֹ", "הִיא", "עִיסָּה", "כְשֵׁירָה.", "כָּל", "שֶׁאֵין", "בָּהּ", "לֹא", "חָלָל", "וְלֹא", "מַמְזֵר", "וְלֹא", "נָתִין.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "כָּל", "שֶׁאֵין", "בָּהּ", "אַחַת", "מִכָּל", "אֵילּוּ", "בִּתָּהּ", "כְּשֵׁירָה", "לִכְהוּנָּה.", "אֲבָל", "מִשְׁפָּחָה", "שֶׁנִּשְׁתַּקַּע", "בָּהּ", "פְּסוּל.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "בּוֹדֵק", "עַד", "אַרְבַּע", "אִימָּהוֹת", "וּמַשִּׂיא.", "וַחֲכָמִים", "אוֹמְרִים.", "בּוֹדֵק", "לְעוֹלָם.", "רַב", "אָמַר.", "זוֹ", "דִבְרֵי", "רִבִּי", "מֵאִיר.", "אֲבָל", "חֲכָמִים", "אוֹמְרִים.", "בּוֹדֵק", "מֵאֵי", "זוֹ", "מִשְׁפָּחָה", "מַשִּׂיאִין", "לִכְהוּנָּה", "וּמַשִּׂיא.", "בְּיַד", "מִי", "הוּא", "בוֹדֵק.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "יֹאשִׁיָּה.", "בּוֹדֵק", "בְּיַד", "קְרוֹבוֹתָיו.", "רִבִּי", "חָמָא", "אֲתַא", "סַבָּא", "אֲמַר", "לֵיהּ.", "מִשִּׁיאִין", "לִכְהוּנָּה", "מִן", "הָדָא", "זַרְעִיתָא.", "אֲמַר", "לֵיהּ.", "אִין.", "וְאַסִּיב", "עַל", "פּוּמֵיהּ.", "רַב", "אֲמַר", "לְחִיָיה", "בְּרֵיהּ.", "נֲחוֹת", "דְּרָג", "וְסַב", "אִיתָא.", "אָמַר", "רִבִּי", "אִידִי", "שְׁכִיחָא", "הָא", "מִילְּתָא", "בְּפוּמְהוֹן", "דְּרַבָּנִן.", "וְאִם", "לֹא", "נִטְמְאָה", "הָאִשָּׁה", "וּטְהוֹרָה", "הִיא.", "מִכֵּיוָן", "שֶׁלֹּא", "נִטְמְאָה", "טְהוֹרָה.", "וְלֹא", "כִיהוּדָה", "בֶּן", "פַּפּוֹס", "שֶׁנּוֹעֵל", "דֶּלֶת", "בִּפְנֵי", "אִשְׁתּוֹ.", "אָמְרוּ", "לֵיהּ.", "נְהוֹגִין", "הֲווֹן", "אַבְהָתָךְ", "עָבְדִין", "כֵן.", "חַד", "כֹּהֵן", "אֲתַא", "לְגַבֵּי", "רִבִּי", "יוֹחָנָן.", "אֲמַר", "לֵיהּ.", "עַבְדִּית", "מַתְנִיתָא.", "נָשָׂאתִי", "אִשָּׁה", "כֹּהֶנֶת", "וּבָדַקְתִּי", "אַחֲרֶיהָ", "אַרְבָּעָה", "אִימָּהוֹת", "שֶׁהֵן", "שְׁמוֹנָה.", "אֲמַר", "לֵיהּ.", "אִין", "הוּא", "עִיקְּרָא", "לָקִי", "מִן", "רֵאשָׁה", "מָאן", "מוֹדַע", "לָךְ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 5).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי"]) else
  if p = «rav» then decide ((attribution2.drop 55).take 3 = ["רַב", "אָמַר.", "זוֹ"]) else
  if p = «rabbi-haggai» then decide ((attribution2.drop 75).take 3 = ["רִבִּי", "חַגַּיי", "בְשֵׁם"]) else
  if p = «rabbi-yoshiah» then decide ((attribution2.drop 78).take 2 = ["רִבִּי", "יֹאשִׁיָּה."]) else
  false

theorem next (n : Nat) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yoshiah» = true) ∧
    (¬stop «rabbi-meir» n ∧ stop «rabbi-meir» (n+1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  simp only [stop, true_and]
  omega
theorem diverge (n : Nat) (c : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yoshiah» = true) ∧
    ((stop «rabbi-meir» n ∧ ¬practice «rav» c) ↔ 4 ≤ n ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [stop,practice]
theorem noDepth (n : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yoshiah» = true) ∧
    (practice «rav» True ∧ ¬practice «rav» False ∧ (stop «rabbi-meir» (n+4))) := by
  refine ⟨by decide, ?_⟩
  simp [practice,stop]

end Talmud.MothersInquiry
