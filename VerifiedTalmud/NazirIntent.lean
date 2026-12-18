import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NazirIntent
open Catalog
set_option autoImplicit false

def oath (p : Person) (e i l : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((e → ¬l) ∧ (¬e ∧ i → l) ∧ (¬e ∧ ¬i → l))

def attribution3 : List String := ["רִבִּי", "מָנָא", "שָׁמַע", "לָהּ", "מִן", "דְּבַתְרָהּ.", "אָמְרוּ", "לוֹ.", "אִם", "יִרְצֶה", "לוֹמַר.", "מֵזִיד", "הָיִיתִי.", "בְּשִׁפְחָה", "חֲרוּפָה", "מָה", "אִית", "לָךְ.", "שׁוֹגֵג", "חַיָיב", "מֵזִיד", "חַיָיב.", "שֶׁיָּכוֹל", "לוֹמַר", "לוֹ.", "הֵיעַרְתִּי", "אֲבָל", "לֹא", "גָמַרְתִּי.", "כַּיי", "דְּאָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "נֶאֱנַסְתִּי", "מִפְּנֵי", "כְשָׁפִים", "שֶׁעָשָׂת", "לִי.", "בִּנְזִירוּת", "מָה", "אִית", "לָךְ.", "שׁוֹגֵג", "חַיָיב", "מֵזִיד", "חַיָיב", "אָנוּס", "חַיָיב.", "בְּפֶתַע", "לְרַבּוֹת", "הַשּׁוֹגֵג.", "בְּפֶתַע", "לְרַבּוֹת", "הַמֵּזִיד.", "תְּנַאי", "הָיָה", "בְלִיבִּי.", "לִכְשֶׁאֲטַמֵּא", "תִּיפְקַע", "נְזִירוּתִי", "מִמֶּנִּי", "תָחוּל", "עָלַי", "נְזִירוּת", "אֲחֶרֶת.", "מִכָּל", "מָקוֹם", "לֹא", "נִתְחַיֵיב", "בִּנְזִירוּת", "עַד", "עַכְשָׁיו.", "תְּנַיי", "הָיָה", "בְלִיבִּי.", "לִכְשֶׁאֲטַמֵּא", "תִּפְקַע", "נְזִירוּתִי", "מִמֶּנִּי", "תָחוּל", "עָלַי", "נְזִירוּת", "אֲחֶרֶת.", "בשביעית", "מָה", "אִית", "לָךְ.", "שׁוֹגֵג", "חַיָיב", "מֵזִיד", "חַיָיב.", "תְּנַי", "בִּדְבָרִים", "אֵין", "תְּנַיי", "בשביעית.", "וְאַתְיָיא", "כֵּיי", "דָמַר", "רִבִּי", "בָּא", "רַב", "יְהוּדָה.", "בְּשׁוֹגֵג", "בְּקָרְבְּנָהּ", "וּבְמֵזִיד", "בְּקָרְבְּנָהּ.", "אֲבָל", "אִם", "אָמַר.", "סָבוּר", "הָיִיתִי", "שֶׁאֵין", "זוֹ", "שְׁבוּעָה.", "פָּטוּר.", "הָא", "כָּל", "אִילֵּין", "מִילַּיָיא", "לֹא", "מָצֵי", "תְנֵָייהּ.", "וָכָא", "מָצֵי", "תְנָיֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «mana-nazir-testimony» then decide ((attribution3.drop 0).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution3.drop 31).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-abba» then decide ((attribution3.drop 101).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem intent (e i : Prop) : (participant «mana-nazir-testimony» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-abba» = true) ∧
    (oath «rav-yehudah-b-yechezkel» e i True ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold oath at *
  grind

theorem contrast (i l : Prop) : (participant «mana-nazir-testimony» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-abba» = true) ∧
    (¬(oath «rav-yehudah-b-yechezkel» True i l ∧ oath «rav-yehudah-b-yechezkel» False i l) ∧ (oath «rav-yehudah-b-yechezkel» True i False ∧ oath «rav-yehudah-b-yechezkel» False i True)) := by
  refine ⟨by decide, ?_⟩
  unfold oath at *
  grind

end Talmud.NazirIntent
