import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyRanking
open Catalog
set_option autoImplicit false

def argument (p : Person) (s d : Prop) := p=«rabbi-nehemiyah» ∧ (s → d) ∧ (¬s → ¬d)

def attribution5 : List String := ["מֵעַתָּה", "בְּמָקוֹם", "שֶׁיֵּשׁ", "בֵּית", "הַמִּדְרַשׁ", "אַל", "יִקְרְאוּ.", "בְּמָקוֹם", "שֶׁאֵין", "בֵּית", "הַמִּדְרַשׁ", "יִקְרְאוּ.", "לֵית", "לָךְ", "אֶלָּא", "כְהָדָא", "דְּתַנֵּי", "רִבִּי", "נְחֶמְיָה.", "דְּתַנֵּי", "רִבִּי", "נְחֶמְיָה.", "מִפְּנֵי", "מָה", "אֵין", "קוֹרִין", "בְּכִתְבֵי", "הַקּוֹדֶשׁ", "אֶלָּא", "מִן", "הַמִּנְחָה", "וּלְמַעֲלָה.", "מִפְּנֵי", "שִׁטְרֵי", "הֶדְיוֹטוֹת.", "שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "שֶׁהוּא", "מוּתָּר.", "אַף", "הוּא", "אוֹמֵר.", "מַה", "בְכָךְ", "שֶׁנִּתְעַסֵּק", "בִּשְׁטָרוֹתַיי.", "מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "שֶׁהוּא", "אָסוּר.", "אַף", "הוּא", "אוֹמֵר.", "כִּתְבֵי", "הַקּוֹדֶשׁ", "אָסוּר.", "שִׁטְרֵי", "הֶדְיוֹטוֹת", "לֹא", "כָל", "שֶׁכֵּן.", "הָדָא", "אָמְרָה.", "שֶׁהַמִּשְׁנָה", "קוֹדֶמֶת", "לַמִּקְרָא.", "וְדָא", "מְסַיְיעָא", "לְהַהִיא", "דְתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "הָעוֹסֵק", "בַּמִּקְרָא", "מִידָּה", "שֶׁאֵינָהּ", "מִדָּה.", "הָעוֹסֵק", "בַּמִּשְׁנָה", "מִידָּה", "שֶׁנּוּטְלִין", "מִמֶּנָּה", "שָׂכָר.", "הָעוֹסֵק", "בַּתַּלְמוּד", "אֵין", "לָךְ", "מִידָּה", "גְדוֹלָה", "מִזּוֹ.", "לְעוֹלָם", "הֲוֵי", "רָץ", "אַחַר", "הַמִּשְׁנָה", "יוֹתֵר", "מִן", "הַתַּלְמוּד.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "הָדָא", "דְאַתְּ", "אָמַר", "עַד", "שֶׁלֹּא", "שִׁיקַּע", "בּוֹ", "רִבִּי", "רוֹב", "מִשְׁנָיוֹת.", "אֲבָל", "מִשֶּׁשִּׁיקַּע", "בּוֹ", "רִבִּי", "רוֹב", "מִשְׁנָיוֹת", "לְעוֹלָם", "הֲוֵי", "רָץ", "אַחַר", "הַתַּלְמוּד", "יוֹתֵר", "מִן", "הַמִּשְׁנָה."]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution5.drop 78).take 6 = ["דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "הָעוֹסֵק"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 110).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabi» then decide ((attribution5.drop 119).take 6 = ["שִׁיקַּע", "בּוֹ", "רִבִּי", "רוֹב", "מִשְׁנָיוֹת.", "אֲבָל"]) else
  false

theorem infer (s d : Prop) (h : argument «rabbi-nehemiyah» s d) : (participant «shimon-bar-yochai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabi» = true) ∧
    ((d ↔ s) ∧ ¬argument «rabbi-nehemiyah» (¬s) d) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  by_cases s <;> grind

theorem constant (s : Prop) : (participant «shimon-bar-yochai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabi» = true) ∧
    (¬∃ d, argument «rabbi-nehemiyah» s d ∧ argument «rabbi-nehemiyah» (¬s) d) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  by_cases s <;> grind

end Talmud.StudyRanking
