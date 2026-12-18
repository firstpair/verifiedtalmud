import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:19. Rabbi Hiyya notes the same negative particle in both verses and Rabbi Yose son of Rabbi Bun reports that the two traditions remain distinct.
MODEL: Treat the operative textual feature as identical. Compare two proposed outcomes only under a hypothesis of dependence on that feature alone. No sanction is decided.
-/
namespace Talmud.NegativeParticleAnalogy
open Catalog

def test (v w : Person) (u x y : Prop) := v=«rabbi-chiyya» ∧ w=«rebbi-yose-b-rebbu-abun» ∧ (u → (x ↔ y))

def attribution19 : List String := ["הֲבָאָתוֹ", "חוּץ", "לַתְּחוּם", "שְׁבוּת.", "הָדָא", "מְסַיְיעָא", "לְהָא", "דָמַר", "רִבִּי", "יוֹנָתָן", "קוֹמֵי", "רִבִּי", "חִיָיה", "רֹבָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בַּר", "יוֹסֵי", "בַּר", "לַקּוֹנִיָּא.", "לוֹקִין", "עַל", "תְּחוּמֵי", "שַׁבָּת", "דְּבַר", "תּוֹרָה.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה", "רַבָּה.", "וַהֲלֹא", "אֵין", "בַּשַּׁבָּת", "אֶלָּא", "סְקִילָה", "וְכָרֵת.", "אָמַר", "לֵיהּ.", "וְהָכְתִיב", "אַל", "תֹּאכְלוּ", "מִמֶּנּוּ", "נָא.", "אָמַר", "לֵיהּ", "מִי", "כְתִיב", "לֹא.", "אַל", "כְּתִיב.", "אָמַר", "לֵיהּ.", "וְהָכְתִיב", "שְׁבוּ", "אִישׁ", "תַּחְתָּיו", "אַל", "יֵצֵא", "אִישׁ", "מִמְּקוֹמוֹ", "בַּיּוֹם", "הַשְּׁבִיעִי.", "אָמַר", "לֵיהּ.", "מַה", "כְתִיב", "לֹא.", "אַל", "כְּתִיב.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אַף", "עַל", "פִּי", "כֵן", "זֶה", "עוֹמֵד", "בִּשְׁמוּעָתוֹ", "וְזֶה", "עוֹמֵד", "בִּשְׁמוּעָתוֹ.", "חֲתִיכַת", "יַבַּלְתּוֹ", "בְּכֶלִי", "שְׁבוּת.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "לֹא", "תַנֵּי", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אֲלָּא", "הֶרְכֵּבוֹ", "וַהֲבָאָתוֹ.", "הָא", "חֲתִיכַת", "יַבַּלְתּוֹ", "לֹא.", "מִן", "בְּגִין", "דּוּ", "סְבַר", "בַּכֶּלִי.", "הָא", "אִין", "לָא", "סְבַר", "בַּכֶּלִי.", "שְׁבוּת.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "מַפְלִיגִין.", "בְּשֶׁנְּטָלָן", "הוּא.", "אֲבָל", "אִם", "נְטָלָן", "אַחֵר", "מָאוּסִין", "הֵן.", "וְהָדֵין", "זֶבַח", "כְּאַחֵר", "הוּא.", "אָמַר", "רִבִּי", "יוֹסֵה.", "שַׁנְיָיא", "הִיא", "הָכָא", "דִכְתִיב", "זֶבַח.", "אָמַר", "רִבִּי", "מָנָא.", "הֲזָיָיה", "שְׁבוּת", "וְאֵילּוּ", "שְׁבוּת.", "הֲזָיָיה", "דוֹחִין", "וְאֵילּוּ", "אֵינָן", "דּוֹחִין.", "אֶלְּא", "שֶׁזֶּה", "בְזֶבַח", "וְזֶה", "בְזוֹבֵחַ.", "מִילְּתֵיהּ", "דְּרִבִּי", "זְעוּרָא", "אָמְרָה.", "הִיא", "זֶבַח", "הִיא", "זוֹבֵחַ.", "תַּנֵּי", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "דְּבַר", "קַפָּרָה", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "תִּמְיהָנִי", "הֵיאַךְ", "קִיבֵּל", "רִבִּי", "לִיעֶזֶר", "מֵרִבִּי", "יְהוּשֻׁעַ", "אֶת", "הַתְּשׁוּבָה", "שֶׁזֶּה", "בְזֶבַח", "וְזֶה", "בְזוֹבֵחַ.", "אָמַר", "לֵיהּ", "בַּר", "קַפָּרָא", "תַמָּה.", "רִבִּי", "לִיעֶזֶר", "לֹא", "תַמָּה."]

def participant (p : Person) : Bool :=
  if p = «jonathan-before-hiyya» then decide ((attribution19.drop 8).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  if p = «rebbi-simeon-b-rebbi-yose-b-laqonia» then decide ((attribution19.drop 15).take 6 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "יוֹסֵי", "בַּר", "לַקּוֹנִיָּא."]) else
  if p = «rabbi-abahu» then decide ((attribution19.drop 90).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution19.drop 94).take 5 = ["תַנֵּי", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution19.drop 141).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «mana-sprinkling» then decide ((attribution19.drop 149).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rav-zera» then decide ((attribution19.drop 166).take 2 = ["דְּרִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution19.drop 174).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «bar-kappara» then decide ((attribution19.drop 198).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution19.drop 185).take 3 = ["קִיבֵּל", "רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution19.drop 188).take 2 = ["מֵרִבִּי", "יְהוּשֻׁעַ"]) else
  false

theorem criterion (u x y : Prop) (h : test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» u x y) (q : ¬(x ↔ y)) :
    (participant «jonathan-before-hiyya» = true ∧
     participant «rebbi-simeon-b-rebbi-yose-b-laqonia» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-sprinkling» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (¬u ∧ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» u (¬x) y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (x y : Prop) :
    (participant «jonathan-before-hiyya» = true ∧
     participant «rebbi-simeon-b-rebbi-yose-b-laqonia» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-sprinkling» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    ((test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x y ∨ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x (¬y)) ∧ ¬(test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x y ∧ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x (¬y))) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.NegativeParticleAnalogy
