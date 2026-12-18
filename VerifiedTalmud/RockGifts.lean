import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RockGifts
open Catalog
set_option autoImplicit false

def allot (p : Person) (w o : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (w=100 ∧ o=100)

def attribution9 : List String := ["מְנַיִין", "לִנְכָסִים", "שֶׁאֵין", "לָהֶן", "אַחֵרָיוּת", "שֶׁהֵן", "נִקְנִין", "עִם", "נְכָסִים", "שֶׁיֵּשׁ", "לָהֶן", "אַחֵרָיוּת", "בְּכֶסֶף", "וּבִשְׁטָר", "וּבַחֲזָקָה.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "חִזְקִיָּה", "רִבִּי", "יוֹנָה", "רִבִּי", "חֲנַנְיָה", "תִּרְתָּיָיה", "בְשֵׁם", "חִזְקִיָּה.", "כְּתִיב", "וַיִּתֵּן", "לָהֶם", "אֲבִיהֶם", "מַתָּנוֹת", "רַבּוֹת", "לְכֶסֶף", "וּלְזָהָב", "וּלְמִגְדָּנוֹת", "עִם", "עָרִים", "בְּצוּרוֹת", "בִּיהוּדָה.", "עַד", "כְדוֹן", "כְּשֶׁהָיוּ", "קַרְקַעוֹת", "וּמְטַלְטְלִין", "בְּמָקוֹם", "אֶחָד.", "הָיוּ", "קַרְקַעוֹת", "בְּמָקוֹם", "אֶחָד", "וּמְטַלְטְלִין", "בְּמָקוֹם", "אַחֵר.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אָמַר", "לָהֶן", "רִבִּי", "אֱלִיעֶזֶר.", "מַעֲשֶׂה", "בִּמְרוֹנִי", "אֶחָד", "שֶׁהָיָה", "דָּר", "בִּיְרוּשָׁלֵם", "וְהָיוּ", "לוֹ", "מְיטַלְטְלִין", "הַרְבֶּה", "וּבִיקֵּשׁ", "לְחַלְּקָן.", "אָמְרוּ", "לוֹ", "אֵין", "אַתְּ", "יָכוֹל", "אֶלָּא", "אִם", "כֵּן", "קָנִיתָ", "קַרְקַע.", "מֶה", "עָשָׂה.", "הָלַךְ", "וְקָנָה", "סֶלַע", "אֶחָד", "בְּצַד", "יְרוּשָׁלֵם.", "אָמַר.", "חֶצְיָיהּ", "צְפוֹנִי", "אֲנִי", "נוֹתֵן", "לִפְלוֹנִי", "עִם", "מֵאָה", "חָבִיּוֹת", "שֶׁל", "יַיִן.", "חֶצְיָיהּ", "דְּרוֹמִית", "אֲנִי", "נוֹתֵן", "לִפְלוֹנִי", "עִם", "מֵאָה", "חָבִיּוֹת", "שֶׁלְּשֶׁמֶן.", "וּבָא", "מַעֲשֶׂה", "לִפְנֵי", "חֲכָמִים", "וְקִיְימוּ", "אֶת", "דְּבָרָיו.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "קוֹמֵי", "רִבִּי", "מָנָא.", "וְלֹא", "שְׁכִיב", "מְרָע", "הוּא.", "לְפִי", "שֶׁבְּכָל", "מָקוֹם", "אֵין", "אָדָם", "מְזַכֶּה", "אֶלָּא", "בִּכְתָב.", "וְכָאן", "אֲפִילוּ", "בִדְבָרִים.", "לְפִי", "שֶׁבְכָל", "מָקוֹם", "אֵין", "אָדָם", "מְזַכֶּה", "עַד", "שֶׁיְּהוּ", "קַרְקַעוֹת", "וּמְטַלְטְלִין", "בְּמָקוֹם", "אֶחָד.", "וְכָאן", "אֲפִילוּ", "קַרְקַעוֹת", "בְּמָקוֹם", "אֶחָד", "וּמְטַלְטְלִין", "בְּמָקוֹם", "אַחֵר.", "אֲמַר", "לֵיהּ.", "לֹא", "כְרִבִּי", "לִיעֶזֶר", "הוּא.", "שַׁנְיָיא", "הִיא", "שְׁכִיב", "מְרָע", "דְּרִבִּי", "לִיעֶזֶר", "הוּא", "שְׁכִיב", "מְרָע", "דְּרַבָּנִין.", "אֲמַר", "לֵיהּ.", "שְׁכִיב", "מְרָע", "דְּרִבִּי", "לִיעֶזֶר", "כְּבָרִיא", "דְּרַבָּנִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 15).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «hizkiyah-b-hiyya» then decide ((attribution9.drop 17).take 3 = ["בְשֵׁם", "חִזְקִיָּה", "רִבִּי"]) else
  if p = «rabbi-yonah» then decide ((attribution9.drop 19).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rebbi-hanina-tortayya» then decide ((attribution9.drop 21).take 3 = ["רִבִּי", "חֲנַנְיָה", "תִּרְתָּיָיה"]) else
  if p = «yehoshafat» then decide ((attribution9.drop 27).take 3 = ["וַיִּתֵּן", "לָהֶם", "אֲבִיהֶם"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution9.drop 54).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution9.drop 123).take 3 = ["רִבִּי", "חֲנַנְיָה", "קוֹמֵי"]) else
  if p = «mana-gifts-with-land» then decide ((attribution9.drop 126).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem total (w o : Nat) (x : allot «rabbi-eliezer-b-hyrcanus» w o) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rebbi-hanina-tortayya» = true ∧
     participant «yehoshafat» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-gifts-with-land» = true) ∧
    (w+o=200 ∧ w=o) := by
  refine ⟨by decide, ?_⟩
  unfold allot at *
  grind

theorem shortage (w o : Nat) (x : allot «rabbi-eliezer-b-hyrcanus» w o) (a b : Nat) (d : a+b<200) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rebbi-hanina-tortayya» = true ∧
     participant «yehoshafat» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-gifts-with-land» = true) ∧
    (a<w ∨ b<o) := by
  refine ⟨by decide, ?_⟩
  unfold allot at *
  grind

end Talmud.RockGifts
