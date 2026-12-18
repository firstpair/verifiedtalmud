import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:7. Rabbi Yohanan accepts either hand after vessel sanctification while the competing account insists on the right hand.
MODEL: Compare compliance with the two tests for a consecrated handful. The flags mark vessel sanctification, right-hand use and application of the stricter condition. Assume either stated route and leave the analogy to ash removal open.
-/
namespace Talmud.ConsecratedHandChoice
open Catalog

def test (v : Person) (c r s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (c ∧ (s → r))

def attribution7 : List String := ["תָּרַם", "בִּשְׂמֹאל.", "תַּפְלוּגְתָא", "דְרִבִּי", "יוֹחָנַן", "וְרִבִּי", "יְהוּדָה", "בֵּירִבִּי.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן.", "קוֹמֶץ", "שֶׁקָּדַשׁ", "בְּכֶלִי", "וְהִקְטִירוֹ", "בֵּין", "בְּיָד", "בֵּין", "בְּכֶלִי", "בֵּין", "בִּימִין", "בֵּין", "בִשְׂמֹאל.", "יְהוּדָה", "בֵּירִבִּי", "אוֹמֵר.", "אוֹ", "כְחַטָּאת", "בְּיָד", "אֹו", "כְאָשָׁם", "בְּכֶלִי.", "וּבִלְבַד", "בִּימִין.", "הָתִיבוֹן.", "וְהָא", "תַנֵּי.", "קִיבֵּל", "בִימִינוֹ", "וְנָתַן", "בִּשְׂמֹאלוֹ", "יַחֲזִיר", "לִימִינוֹ.", "אִם", "בִּשְׂמֹאל", "הוּא", "מַחֲזִיר", "לַמִּזְבֵּחַ", "לֹא", "כָל", "שֵׁכֵּן", "לָבֶּזֶךְ.", "אָמַר", "רִבִּי", "לָא.", "אִם", "שְׂנָיָיא", "אָדָם", "רִבִּי", "לָעְזָר", "בְּרִבִּי", "שִׁמְעוֹן", "שְׁנָיָיהּ.", "דְּתַנֵּי.", "רִבִּי", "אֶלְעָזָר", "בְּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֵינָהּ", "צְרִיכָה", "קִידּוּשׁ", "בֶּזֶךְ.", "אַתְיָא", "דְּרִבִּי", "לָעְזָר", "בְּירִבִּי", "שִׁמְעוֹן", "בְּשִׁיטַּת", "רִבִּי", "שִׁמְעוֹן", "אָבִיו.", "דְּתַנִּינָן", "תַּמָּן.", "שֶׁלֹּא", "בִכְלִי", "שָׁרֵת", "פְּסוּלָה.", "וְרִבִּי", "שִׁמְעוֹן", "מַכְשִׁיר.", "מַאי", "כְדוֹן.", "רַבָּנִן", "דְּאִית", "לוֹן", "כְּלִי", "שָׁרֵת", "צְרִיכָה", "לוֹן", "לְיָמִין.", "רִבִּי", "שִׁמְעוֹן", "[דְּ]לֵית", "לֵיהּ", "כְּלִי", "שָׁרֵת", "לֹא", "צְרִיכָה", "לֵיהּ", "לְיָמִין.", "אָמַר", "רִבִּי", "מָנָא.", "וּתְמִיהַּ", "אֲנָא", "הֵיךְ", "רַבָּנִן", "מְדַמֵּיי", "תְרוּמַת", "הַדֶּשֶׁן", "לְהַקְטָרָה.", "וְלָא", "דַמְיָא", "אֶלָּא", "לִקְמִיצָה.", "שֶׁזּוּ", "בַהֲרָמָה", "וְזוֹ", "בַהֲרָמָה."]

def participant (p : Person) : Bool :=
  if p = «judah-ben-rebbi-hand» then decide ((attribution7.drop 23).take 3 = ["יְהוּדָה", "בֵּירִבִּי", "אוֹמֵר."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution7.drop 53).take 2 = ["רִבִּי", "לָא."]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution7.drop 64).take 4 = ["רִבִּי", "אֶלְעָזָר", "בְּירִבִּי", "שִׁמְעוֹן"]) else
  if p = «shimon-bar-yochai» then decide ((attribution7.drop 79).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אָבִיו."]) else
  if p = «mana-ash-removal» then decide ((attribution7.drop 112).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem criterion (c r : Prop) :
    (participant «judah-ben-rebbi-hand» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «mana-ash-removal» = true) ∧
    (test «rabbi-yochanan-b-napacha» c r False ∧ ¬test «rabbi-yochanan-b-napacha» c r True ↔ c ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c r s : Prop) (h : test «rabbi-yochanan-b-napacha» c r s) :
    (participant «judah-ben-rebbi-hand» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «mana-ash-removal» = true) ∧
    ((test «rabbi-yochanan-b-napacha» c (¬r) s ↔ ¬s) ∧ ¬test «rabbi-yochanan-b-napacha» (¬c) r s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ConsecratedHandChoice
