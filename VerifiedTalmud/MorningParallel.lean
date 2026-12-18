import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MorningParallel
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:1:11.
MODELING: Compare Yohanan’s restriction of the parallel to evening against Jeremiah’s extension to morning. The loaf objection is not resolved here. -/

def narrow (p : Person) (evening : Prop) := p=«rabbi-yochanan-b-napacha» ∧ evening

def expanded (morning : Prop) (evening : Prop) := morning ∨ evening

def attribution11 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "אַתְיָא", "דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "כְּמָאן", "דְּאָמַר", "לְעִיתּוֹתֵי", "עֶרֶב.", "דְּתַנֵּי", "רִבִּי", "דּוֹסָא", "אוֹמֵר", "כָּל", "מַה", "שֶׁיְּלַקְּטוּ", "עֲנִיִים", "בֵּין", "הָעֳמָרִים", "הֶבְקֵר", "הֲרֵי", "הוּא", "הֶבְקֵר.", "רִבִּי", "יוּדָה", "אוֹמֵר", "לְעִיתּוֹתֵי", "עֶרֶב", "וַחֲכָמִים", "אוֹמְרִים", "אֵין", "הֶבְקֵר", "אַנָּסִין", "הֶבְקֵר", "שֶׁאֵין", "אָנוּ", "אֲחֵרָאִין", "לְרַמַּאִין.", "בְּרַם", "כְּמָאן", "דְּאָמַר", "בְּשַׁחֲרִית", "לֹא", "אַתְיָא.", "וְיֵשׁ", "אָדָם", "מַבְקֵר", "בִּמְחוּבָּר", "לְקַרְקַע.", "אָמַר", "רִבִּי", "יִרְמְיָה", "אֲפִילוּ", "כְּמָאן", "דְּאָמַר", "בְּשַׁחֲרִית", "אַתְיָא", "הוּא.", "וְלָאו", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "הִיא.", "וְעוֹד", "הוּא", "אִית", "לֵיהּ", "מְשִׁיכָתוֹ", "שֶּׁלְמַעֲשֵׂר", "שֵׁינִי", "הִיא", "פְדִיָיתוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "וְהַיְינוֹ", "וְקָם", "לוֹ.", "אִילּוּ", "רָאָה", "כִכָּר", "מִתְגַּלְגֵּל", "בַּנָּהָר", "וְאָמַר", "כִּכָּר", "זֶה", "הֶקְדֵּשׁ", "שֶׁמָּא", "כְלוּם", "אָמַר.", "אָמַר", "רִבִּי", "יִרְמְיָה", "עַד", "דְּאַתְּ", "מַקְשֵׁי", "לֵיהּ", "בְּשַׁחֲרִית", "קַשְׁיָיתָהּ", "לְעִיתּוֹתֵי", "עֶרֶב.", "אָמַר", "לֵיהּ", "מָאן", "דְּאִיתֵיהּ", "לֵיהּ", "לְעִיתּוֹתֵי", "עֶרֶב.", "לֵית", "לֵיהּ", "לְאִילֵּין", "קַשְׁיָיתָא."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution11.drop 4).take 4 = ["דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-dosa» then decide ((attribution11.drop 13).take 2 = ["רִבִּי", "דּוֹסָא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution11.drop 26).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution11.drop 52).take 4 = ["אָמַר", "רִבִּי", "יִרְמְיָה", "אֲפִילוּ"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution11.drop 77).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem contestedApplication (morning : Prop) (evening : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-dosa» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (expanded morning evening ∧ ¬narrow «rabbi-yochanan-b-napacha» evening ↔ morning ∧ ¬evening) := by
  refine ⟨by decide, ?_⟩
  unfold narrow expanded at *
  grind

theorem sharedApplication (morning : Prop) (evening : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-dosa» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (evening → (expanded (¬morning) evening ↔ narrow «rabbi-yochanan-b-napacha» evening)) := by
  refine ⟨by decide, ?_⟩
  unfold narrow expanded at *
  grind

end Talmud.MorningParallel
