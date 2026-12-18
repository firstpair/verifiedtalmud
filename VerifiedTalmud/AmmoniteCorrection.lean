import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AmmoniteCorrection
open Catalog
set_option autoImplicit false

def reading (p : Person) (a b : Prop) := p=«rabbi-zakkai» ∧ a ∧ ¬b ∨ p=«rabbi-yochanan-b-napacha» ∧ a ∧ b

def attribution5 : List String := ["תַּנָּה", "רִבִּי", "זַכַּיי", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "בַּת", "גֵּר", "עַמּוֹנִי", "כְשֵׁירָה.", "בַּת", "גִּיּוֹרֶת", "עֲמּוֹנִית", "פְּסוּלָה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "בַּבְלַיָיא.", "עָבַרְתָּ", "בְיָדְךָ", "תְּלָתָא", "נְהָרִין", "וְאִתְבַּדְתָּ.", "אֶלָּא", "הִיא", "בַּת", "גֵּר", "עַמּוֹנִי", "הִיא", "בַּת", "גִּיּוֹרֶת", "עֲמּוֹנִית", "כְּשֵׁירָה.", "רִבִּי", "יוֹסָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "כֵן", "צְרִיכָה", "בְּשֶׁהָיְתָה", "אִמָּהּ", "מִיִּשְׂרָאֵל.", "שֶׁלֹּא", "תֹאמַר.", "כְּשֵׁם", "שֶׁנִּתְחַלְלָה", "אִמָּהּ", "כָּךְ", "נִתְחַלְלָה", "בִתָּהּ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּשֵׁירָה", "אֲפִילוּ", "לְכֹהֵן", "גָּדוֹל.", "מַה", "טַעֲמָא.", "בְּעַמָּיו.", "עַם", "שֶׁהֵן", "עֲשׂוּיִין", "שְׁנֵי", "עַמְמִין.", "זְכָרִים", "אֲסוּרִין", "וּנקֵיבוֹת", "מוּתָּרוֹת.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "פְדָת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "בַּת", "גֵּר", "עַמּוֹנִי", "פְסוּלָה", "שֶׁהִיא", "בָאָה", "מִטִּיפָּה", "פְסוּלָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "וְתַנֵּי", "כֵן.", "עַמְמִין", "זֶה", "בַזֶּה", "עַד", "שֶׁלֹּא", "נִתְגַּיְירוּ", "זְכָרִים", "אֲסוּרִין", "אִיסּוּר", "עוֹלָם", "וּנקֵיבוֹתֵיהֶן", "מוּתָּרוֹת", "מִיָּד.", "נִתְגַּיְירוּ", "זְכָרִים", "אֲסוּרִין", "אִיסּוּר", "עוֹלָם", "וּנקֵיבוֹתֵיהֶן", "מוּתָּרוֹת", "לְאַחַר", "שְׁלֹשָׁה", "דוֹרוֹת.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "אָחָא.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "מְנַיַין", "אַתָּה", "אוֹמֵר.", "אֶחָד", "מִכָּל", "מִשְׁפְּחוֹת", "הָאֲרָצוֹת", "שֶׁבָּא", "עַל", "אַחַת", "מִן", "הַכְּנַעֲנִים", "וְיָלְדָה", "מִמֶּנּוּ", "בֵּן", "מוּתָּר", "לִקְנוֹתוֹ", "עֶבֶד.", "תַּלְמוּד", "לוֹמַר", "אֲשֶׁר", "הוֹלִידוּ", "בְאַרְצְכֶם.", "וְלֹא", "מִן", "הַגָּרִים", "אֲשֶּׁר", "בָּאָרֶץ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 34).take 2 = ["רִבִּי", "יוֹסָה"]) else
  if p = «rabbi-abahu» then decide ((attribution5.drop 53).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-haggai» then decide ((attribution5.drop 74).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-pedat» then decide ((attribution5.drop 77).take 2 = ["רִבִּי", "פְדָת."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 79).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution5.drop 123).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rav-aha» then decide ((attribution5.drop 125).take 2 = ["בְשֵׁם", "אָחָא."]) else
  false

theorem change (a b u v : Prop) (h : reading «rabbi-zakkai» a b) (k : reading «rabbi-yochanan-b-napacha» u v) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-pedat» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true) ∧
    ((a ↔ u) ∧ (b ↔ ¬v)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

theorem test (a b : Prop) (h : reading «rabbi-zakkai» a b ∨ reading «rabbi-yochanan-b-napacha» a b) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-pedat» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true) ∧
    ((b ↔ reading «rabbi-yochanan-b-napacha» a b) ∧ ¬(b ∧ ¬a)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

end Talmud.AmmoniteCorrection
