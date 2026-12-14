import VerifiedTalmud.Catalog
/-! 4:2:3. A true flag marks the daughter’s handiwork, which the verse is read to exclude. A true flag marks work done in the father’s lifetime. Rabbi Imi bar Papi and Rabbi Matana are not linked. -/
namespace Talmud.DaughtersHandiworkAfterDeath
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "שָׁלַח", "לְרַב", "נַחְמָן", "בַּר", "יַעֲקֹב", "וּלְרִבִּי", "אִימִּי", "בַּר", "פַּפַּי.", "מַעֲשֵׂה", "יְדֵי", "הַבַּת", "שֶׁלְּמִי.", "אָמְרוּ", "לֵיהּ.", "שׁוֹקֵד", "אָמַר.", "לְעַצְמָהּ.", "מַנִּי", "שׁוֹקֵד.", "שְׁמוּאֵל.", "אָמַר", "רִבִּי", "מַתָּנָה.", "בְּשֵּׁם", "רִבִי", "אָמְרוּהָ", "וּמִדְרָשׁ", "אָמְרוּהָ.", "וְהִתְנַחַלְתֶּם", "אוֹתָם", "לִבְנֵיכֶם", "אַחֲרֵיכֶם", "לָרֶשֶׁת", "אֲחוּזָה.", "אוֹתָם", "לִבְנֵיכֶם.", "לֹא", "בְנוֹתֵיכֶם", "לִבְנֵיכֶם.", "בְּמַעֲשֵׂה", "יְדֵי", "הַבַּת", "הַכָּתוּב", "מְדַבֵּר.", "אָמַר", "רִבִּי", "יוּדָן.", "מַתְנִיתָא", "אָמְרָה", "כֵן", "מַעֲשֵׂה", "יָדֶיהָ", "וּמְצִיאָתָהּ", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "גָּבָת", "וּמֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאַחִין.", "מַעֲשֵׂה", "שֶׁעָשָׂת", "בְּחַיֵי", "הָאָב.", "אֲבָל", "עָשָׂת", "לְאַחַר", "מִיתַת", "הָאָב", "כָּל", "עַמָא", "מוֹדוּ", "שֶׁהֵן", "שֶׁלְּעַצְמָהּ."]

abbrev inheritedBySons (daughtersEarnings : Bool) := !daughtersEarnings
abbrev toBrothers (earnedInFathersLife : Bool) := earnedInFathersLife

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["לְרַב", "נַחְמָן", "בַּר", "יַעֲקֹב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rabbi-yudan» then decide ((words.drop 48).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 39).take 3 = ["לֹא", "בְנוֹתֵיכֶם", "לִבְנֵיכֶם."]) ∧
    (inheritedBySons d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 70).take 10 = ["אֲבָל", "עָשָׂת", "לְאַחַר", "מִיתַת", "הָאָב", "כָּל", "עַמָא", "מוֹדוּ", "שֶׁהֵן", "שֶׁלְּעַצְמָהּ."]) ∧
    (toBrothers e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DaughtersHandiworkAfterDeath
