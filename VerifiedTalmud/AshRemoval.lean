import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AshRemoval
open Catalog
set_option autoImplicit false

def criterion (p : Person) (a g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∨ p=«rabbi-shimon-b-lakish» ∧ g

def attribution3 : List String := ["זָר", "שֶׁתָּרַם.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חַיָיב.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "פָּטוּר.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "עֲבוֹדַת", "מַתָּנָה.", "יָצָא", "זֶה", "שֶׁהוּא", "בַהֲרָמָה.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "יוֹחָנָן.", "לְכָל", "דְּבַר", "הַמִּזְבֵּחַ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב.", "אַרְבַּע", "עֲבוֹדוֹת", "שֶׁהַכֹּהֵן", "מִתְחַיֵיב", "עֲלֵיהֶן", "מִבַּחוּץ", "זָר", "מִתְחַיֵיב", "עֲלֵיהֶן", "מִבִּפְנִים.", "וְאֵי", "זֹו", "זּוֹ.", "זוֹ", "הַקְטָרָה", "וּזְרִיקָה", "וְנִיסּוּךְ", "הַמַּיִם", "וְהַיַּיִן.", "וְאַתְיָא", "כְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "לֵוִי", "אָמַר.", "אֲפִילוּ", "לִתְרוּמַת", "הַדֶּשֶׁן.", "וְאַתְיָא", "כְרִבִּי", "יוֹחָנָן.", "חַתָּה", "גְחָלִים.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וּדְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הוֹצִיא", "שְׁאָר", "הַדֶּשֶׁן.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וּדְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אַתְיָא", "כְמָאן", "דְּאָמַר.", "אֲחֵרִים.", "פְּחוּתִים", "מֵהֶן.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "אֲחֵרִים.", "לְרַבּוֹת", "בַּעֲלֵי", "מוּמִין.", "הִיא", "זָר", "הִיא", "בַעַל", "מוּם.", "הַכֹּל", "מוֹדִין", "בְּזָר", "שֶׁסִּידֵּר", "מַעֲרָכָה", "שֶׁלְעֵצִים", "שֶׁהוּא", "חַיָיב.", "אָמַר", "רִבִּי", "זְעוּרָא.", "וּבִלְבַד", "שְׁנֵי", "גֵיזִירֵי", "עֵצִים", "שֶׁהַכָּתוּב", "מַזְהִיר", "עֲלֵיהֶן", "לַעֲבוֹדַת", "כְּהוּנָה.", "וְנָתְנוּ", "בְּנֵי", "אַהֲרֹן", "הַכֹּהֵן", "אֵשׁ", "עַל", "הַמִּזְבֵּחַ", "וְעָרְכוּ", "עֵצִים."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 31).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rav» then decide ((attribution3.drop 35).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «levi-b-sisi» then decide ((attribution3.drop 61).take 2 = ["לֵוִי", "אָמַר."]) else
  if p = «rav-zera» then decide ((attribution3.drop 115).take 2 = ["רִבִּי", "זְעוּרָא."]) else
  if p = «aaron» then decide ((attribution3.drop 127).take 2 = ["בְּנֵי", "אַהֲרֹן"]) else
  false

theorem removal (a g : Prop) : (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav-zera» = true ∧
     participant «aaron» = true) ∧
    ((criterion «rabbi-yochanan-b-napacha» a g ∧ ¬criterion «rabbi-shimon-b-lakish» a g) ↔ a ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold criterion at *
  grind

theorem reverse (a g : Prop) (x : g → a) : (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav-zera» = true ∧
     participant «aaron» = true) ∧
    ((criterion «rabbi-shimon-b-lakish» a g → criterion «rabbi-yochanan-b-napacha» a g) ∧ ((criterion «rabbi-yochanan-b-napacha» a g ↔ criterion «rabbi-shimon-b-lakish» a g) ↔ (a ↔ g))) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold criterion at *
  grind

end Talmud.AshRemoval
