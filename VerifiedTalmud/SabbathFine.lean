import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SabbathFine
open Catalog
set_option autoImplicit false

def cooking (p : Person) (i d m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((m ↔ i ∧ d))

def attribution10 : List String := ["דְּתַנֵּי.", "הַמְעַשֵּׂר", "וְהַמְבַשֵּׁל", "בַּשַּׁבָּת", "בְּשׁוֹגֵג", "יֵאָכֵל.", "וּמֵזִיד", "לֹא", "יֵאָכֵל.", "דְּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "שׁוֹגֵג", "יֵאָכֵל", "לְמוֹצָאֵי", "שַׁבָּת.", "מֵזִיד", "לֹא", "יֵאָכֵל.", "רִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר", "אוֹמֵר.", "שׁוֹגֵג", "יֵאָכֵל", "לְמוֹצָאֵי", "שַׁבָּת", "לַאֲחֵרִים", "וְלֹא", "לוֹ.", "מֵזִיד", "לֹא", "לוֹ", "וְלֹא", "לַאֲחֵרִים.", "שְׁמוּאֵל", "כְּרִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר.", "רַב", "כַּד", "הֲוָה", "מוֹרֵי", "בַחֲבוּרָתֵיהּ", "הֲוָה", "אֲמַר", "כְּרִבִּי", "מֵאִיר.", "בַּצִּיבּוּרָא", "הֲוָה", "מוֹרֵי", "כְּרִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בַּר", "כַּרְסָנָה.", "כְּרִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "דָרַשׁ", "לוֹן.", "דְּתַנֵּי.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אָמַר", "מִשּׁוּם", "אָבִיו.", "כָּל", "דָּבָר", "שֶׁחַיָיבִין", "עַל", "זְדוֹנוֹ", "כָּרֵת", "וְעַל", "שִׁגְגָתוֹ", "חַטָּאת", "וַעֲשָׂאוֹ", "בַשַּׁבָּת.", "בֵּין", "שׁוּגֵג", "בֵּין", "מֵזִיד", "אָסּוּר", "בֵּין", "לוֹ", "בֵין", "לַאֲחֵרִים.", "וְכָל", "דָּבָר", "שֶׁאֵינָן", "חַיָיבִין", "עַל", "זְדוֹנוֹ", "כָּרֵת", "וְעַל", "שִׁגְגָתוֹ", "חַטָּאת", "וַעֲשָׂאוֹ", "בַשַּׁבָּת.", "שׁוֹגֵג", "יֵאָכֵל", "לְמוֹצָאֵי", "שַׁבָּת", "לַאֲחֵרִים", "וְלֹא", "לוֹ.", "מֵזִיד.", "לֹא", "לוֹ", "וְלֹא", "לַאֲחֵרִים.", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אַתְּ", "מַה", "אָמַר.", "אָמַר", "לוֹן.", "אֲנִי", "אֵין", "לִי", "אֶלָּא", "מִשְׁנָה.", "הַמְעַשֵּר", "וְהַמְבַשֵּׁל", "בַּשַּׁבָּת.", "שׁוֹגֵג", "יֵאָכֵל.", "מֵזִיד", "לֹא", "יֵאָכֵל.", "שָׁמַע", "רַב", "חִסְדָּא", "וָמַר.", "הוּתְרוּ", "הַשַּׁבָּתוֹת.", "רַב", "חוּנָה", "בְשֵׁם", "רַב", "וְתַנֵּי", "רִבִּי", "חִיָיא", "כֵן.", "בָּרִאשֹׁנָה", "הָיוּ", "אוֹמְרִים.", "הַשֹּׁכֵיחַ", "תַּבְשִׁיל", "עַל", "גַּבֵּי", "כִירָה", "וְקָדְשָׁה", "עָלָיו", "אֶת", "הַשַּׁבָּת.", "שׁוֹגֵג", "יֵאָכֵל.", "מֵזִיד", "לֹא", "יֵאָכֵל.", "נֶחְשְׁדוּ", "לִהְיוֹת", "מַנִּיחִין", "מְזִידִין.", "וְאוֹמְרִים.", "שֹׁכֵיחִין", "הָיִינוּ.", "וְאָסְרוּ", "לָהֶן", "אֶת", "הַשּׁוֹכֵחַ.", "וְהָכָא", "אָמְרוּ", "כֵן.", "אָמַר", "רִבִּי", "אִילָא.", "נֶחְשְׁדוּ", "לִהְיוֹת", "מַנִּיחִין", "וְלֹא", "נֶחְשְׁדוּ", "לִהְיוֹת", "מְבַשְּׁלִין.", "וְקָנְסוּ", "בְמַנִּיחַ", "וְלֹא", "קָנְסוּ", "בִמְבַשֵּׁל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution10.drop 9).take 3 = ["דְּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((attribution10.drop 22).take 3 = ["רִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר"]) else
  if p = «shmuel-(amora)» then decide ((attribution10.drop 38).take 2 = ["שְׁמוּאֵל", "כְּרִבִּי"]) else
  if p = «rav» then decide ((attribution10.drop 42).take 2 = ["רַב", "כַּד"]) else
  if p = «rebbi-simeon-b-carsana» then decide ((attribution10.drop 58).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "כַּרְסָנָה."]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution10.drop 68).take 5 = ["דְּתַנֵּי.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution10.drop 74).take 2 = ["מִשּׁוּם", "אָבִיו."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 121).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-chisda» then decide ((attribution10.drop 143).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rav-huna» then decide ((attribution10.drop 148).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rabbi-chiyya» then decide ((attribution10.drop 153).take 2 = ["רִבִּי", "חִיָיא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution10.drop 188).take 2 = ["רִבִּי", "אִילָא."]) else
  false

theorem timing (i d m : Prop) (x : cooking «rabbi-yehudah-b-ilai» i d m) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yohanan-hasandlar» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true ∧
     participant «rebbi-simeon-b-carsana» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    ((i ∧ ¬m ↔ i ∧ ¬d) ∧ (m → i)) := by
  refine ⟨by decide, ?_⟩
  unfold cooking at *
  grind

theorem change (i d m : Prop) (x : cooking «rabbi-yehudah-b-ilai» i d m) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yohanan-hasandlar» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true ∧
     participant «rebbi-simeon-b-carsana» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    ((cooking «rabbi-yehudah-b-ilai» i (¬d) m ↔ ¬i)) := by
  refine ⟨by decide, ?_⟩
  unfold cooking at *
  grind

end Talmud.SabbathFine
