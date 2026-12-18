import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OralDivision
open Catalog
set_option autoImplicit false

def division (p : Person) (i m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∨ m) ∨ p=«rabbi-shimon-b-lakish» ∧ i

def attribution7 : List String := ["רִבִּי", "אוֹמֵר", "לַחֲבֵרַיָיא.", "הֲווּ", "יָדְעִין", "דְּאִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אֵבֶר", "מִן", "הַחַי", "שֶׁחִלְּקוֹ", "וַאֲכָלוֹ.", "דִּבְרֵי", "הַכֹּל", "פָּטוּר.", "מַה", "פְלִיגִין.", "בְּשֶׁחִלְּקוֹ", "בְפִיו", "וַאֲכָלוֹ.", "רִבִּי", "יוֹחָנָן", "עֲבַד", "פִּיו", "כְּלִפְנִים.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "עֲבַד", "פִּיו", "כִּלְחוּץ.", "אָמְרִין", "לֵיהּ.", "אַתְּ", "מָה", "אֲמַר.", "אֲמַר", "לוֹן.", "אֲנָא", "אָמְרִי", "לְכוֹן.", "הָרֵי", "עוֹלָם", "פְּלִיגִין", "וְאַתּוּן", "אָמְרִין", "אָכֵן.", "אִין", "כֵּינִי", "אֲפִילוּ", "חִלְּקוֹ", "בַּחוּץ", "וַאֲכָלוֹ", "יְהֵא", "חַיָיב.", "לָמָּה.", "דֶּרֶךְ", "אֲכִילָה", "הִיא.", "נְמָלָה", "שֶׁחִלְּקָהּ", "בְּפִיו", "וַאֲכָלָהּ.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "מַיְישָׁא", "שָׁאַל", "לְרִבִּי", "זְעִירָה.", "עֲנָבָה", "שֶׁחִלְּקָהּ", "בְּפִיו", "וַאֲכָלָהּ.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אָמַר", "לֵיהּ.", "תַּמָּן", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "אִיסּוּר", "וְטוּמְאָה.", "מָקוֹם", "שֶׁבָּטְלָה", "טוּמְאָתוֹ", "בָּטְלָה", "אִיסּוּרוֹ.", "בְּרַם", "הָכָא", "יֵשׁ", "כָּאן", "אִיסּוּר", "וְאֵין", "כָּאן", "טוּמְאָה.", "רִבִּי", "בָּא", "בְּרִבִּי", "מָמָל", "בָּעֵי.", "כְּזַיִת", "מַצָּה", "שֶׁחִלְּקוֹ", "בְּפִיו", "וַאֲכָלוֹ.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בְּכָל", "מָקוֹם", "לֹא", "נֶהֱנֶה", "חִיכּוֹ", "כְּזַיִת.", "רַבָּנִין", "דְּקַיְסָרִין", "אָמְרֵי.", "רִבִּי", "נִיסָא", "שָׁאַל.", "פְּרֵידִים", "שֶׁלְּרִימּוֹן", "שֶׁלְּעָרְלָה", "שֶׁחִלְּקוֹ", "בְּפִיו", "וַאֲכָלוֹ.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מָה", "אֲנָן", "קַיָימִין.", "אִי", "מִשּׁוּם", "מַשְׁקֶה.", "כְּבַר", "תַנִּינָן.", "אֵין", "מְטַמֵּא", "מִשֵּׁם", "מַשְׁקֶה", "אֶלָּא", "הַיּוֹצֵא", "מִן", "הַזֵּיתִים", "וּמִן", "הָעֲנָבִים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "תִּיפְתָּר", "שֶׁבְּלָעָן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 0).take 3 = ["רִבִּי", "אוֹמֵר", "לַחֲבֵרַיָיא."]) else
  if p = «rabbi-meyasha» then decide ((attribution7.drop 76).take 2 = ["רִבִּי", "מַיְישָׁא"]) else
  if p = «rav-zera» then decide ((attribution7.drop 79).take 2 = ["לְרִבִּי", "זְעִירָה."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution7.drop 113).take 4 = ["רִבִּי", "בָּא", "בְּרִבִּי", "מָמָל"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution7.drop 131).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rebbi-nasa» then decide ((attribution7.drop 144).take 2 = ["רִבִּי", "נִיסָא"]) else
  false

theorem gap (i m : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-meyasha» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-nasa» = true) ∧
    ((division «rabbi-yochanan-b-napacha» i m ∧ ¬division «rabbi-shimon-b-lakish» i m) ↔ m ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

theorem outside (i m : Prop) (h : ¬division «rabbi-yochanan-b-napacha» i m) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-meyasha» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-nasa» = true) ∧
    (¬division «rabbi-shimon-b-lakish» i m ∧ ¬m ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

end Talmud.OralDivision
