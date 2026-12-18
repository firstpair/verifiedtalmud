import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TiufaQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:1:2.
MODELING: Tiufa asks whether both conditions may be excluded from the prohibition. The response assumes one inclusion and one exclusion and selects the one needing bodily action. -/

def alternative (p : Person) (bodily : Prop) (mourning : Prop) := p=«the-reddish-rebbi-tiufa» ∧ ¬bodily ∧ ¬mourning

def one (bodily : Prop) (mourning : Prop) := (bodily ∨ mourning) ∧ ¬(bodily ∧ mourning)

def attribution2 : List String := ["הלכה:", "הֶעָרֵל", "וְכָל", "הַטְּמֵאִים", "כול׳.", "אִישׁ", "אִישׁ", "לְרַבּוֹת", "אֶת", "הֶעָרֵל.", "אוֹ", "אִישׁ", "אִישׁ", "לְרַבּוֹת", "אֶת", "הָאוֹנֵן.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה.", "כְּתִיב", "כָּל", "זָר", "לֹא", "יֹאכַל", "קוֹדֶשׁ.", "מִשּׁוּם", "זָרוּת", "אָסַרְתִי", "לָךְ", "וְלֹא", "אָסַרְתִי", "לָךְ", "מִשּׁוּם", "עָרְלָה.", "רִבִּי", "טִיוּפָא", "סִמּוּקָא", "בָּעֵי", "קֹמֵי", "רִבִּי", "יוֹסֵי.", "אוֹ", "נֹאמַר.", "זָרוּת", "אָסַרְתִי", "וְלֹא", "אָסַרְתִי", "מִשּׁוּם", "עָרְלָה", "וּמִשּׁוּם", "אֲנִינָה.", "אָמַר", "לֵיהּ.", "מֵאַחַר", "שֶׁכָּתוּב", "אֶחָד", "מַרְבֶּה", "וְאֶחָד", "מְמָעֵט.", "מַרְבֶּה", "אֲנִי", "אֶת", "הֶעָרֵל", "שֶּׁהוּא", "מְחוּסָּר", "מַעֲשֶׂה", "מִגּוּפוֹ.", "וּמוֹצִיא", "אֶת", "הָאוֹנֵן", "שֶׁאֵינוֹ", "מְחוּסָּר", "מַעֲשֶׂה", "מִגּוּפוֹ.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "נֶאֱמַר", "תּוֹשָׁב", "וְשָׂכִיר", "בְּפֶסַח", "וְנֶאֱמַר", "תּוֹשָׁב", "וְשָׂכִיר", "בִּתְרוּמָה.", "מַה", "תּוֹשַׁב", "וְשָׂכִיר", "הָאָמוּר", "בְּפֶסַח", "פָּסַל", "בּוֹ", "אֶת", "הֶעָרֵל.", "אַף", "תּוֹשָׁב", "וְשָׂכִיר", "הָאָמוּר", "בִּתְרוּמָה", "פָּסַל", "בּוֹ", "אֵֶת", "הֶעָרֵל.", "רִבִּי", "חַגַּיי", "בְּעָא.", "אִי", "מַה", "תּוֹשָׁב", "וְשָׂכִיר", "הָאָמוּר", "בְּפֶסַח", "פָּסַל", "בּוֹ", "אֶת", "הָאוֹנֵן.", "אַף", "תּוֹשָׁב", "וְשָׂכִיר", "הָאָמוּר", "בִּתְרוּמָה", "נִפְסוֹל", "בּוֹ", "אֶת", "הָאוֹנֵן.", "אָמַר", "רִבִּי", "הִילָא.", "לֹא", "לָמְדוּ", "תַּחַת", "תַּחַת", "אֶלָּא", "דְבָרִים", "הָאֲמוּרִין", "בַּפָּרָשָׁה.", "טוּמְטוּם", "וְאַנְדרוֹגִינֹס", "מִמָּקוֹם", "אַחֵר", "בָּאוּ.", "אוֹנֵן", "מִמַּעֲשֵׂר", "שֵׁינִי", "בָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution2.drop 17).take 4 = ["רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 40).take 3 = ["קֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-akiva» then decide ((attribution2.drop 78).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution2.drop 82).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-haggai» then decide ((attribution2.drop 111).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution2.drop 134).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem blockedReading (bodily : Prop) (mourning : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (one bodily mourning → ¬alternative «the-reddish-rebbi-tiufa» bodily mourning) := by
  refine ⟨by decide, ?_⟩
  unfold alternative one at *
  grind

theorem remainingChoice (bodily : Prop) (mourning : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (¬alternative «the-reddish-rebbi-tiufa» bodily mourning → ¬mourning → bodily) := by
  refine ⟨by decide, ?_⟩
  unfold alternative at *
  grind

end Talmud.TiufaQuestion
