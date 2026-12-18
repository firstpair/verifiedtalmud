import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:2:7. Rabbi Yose son of Rabbi Abun objects to treating desecration as a matter of appearances.
MODEL: Compare an appearance-only objection with one allowing a substantive independent ground, without settling the reported silence.
-/
namespace Talmud.AppearanceOrDesecration
open Catalog

def test (v : Person) (a s d : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (a ∨ (s ∧ d))

def attribution7 : List String := ["בָּעוּן", "קוֹמֵי", "רִבּי", "זְעִירָא", "כְּהָדָא", "כֹּהֵן", "לְיִשְׂרָאֵל", "מַה.", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "לֹא", "אֲגִיבוּן.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "אָחָא", "אָמַר", "הָכֵין", "אֲמַר", "לוֹן", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה", "כֹּהֵן", "לְיִשְׂרָאֵל", "לָמָּה", "הוּא", "אָסוּר", "לֹא", "מִפְּנֵי", "מַרְאִית", "הָעַיִן", "אוֹף", "רִבִּי", "יוֹחָנָן", "אִית", "לֵיהּ", "יִשְׂרָאֵל", "לְיִשְׂרָאֵל", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "חִילּוּל", "קֳדָשִׁים", "יֵשׁ", "כַּאן", "וְתֹמַר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "וְעוֹד", "מִן", "הָדָא", "דְתַנִּי", "הַכֹּהֲנִים", "וְהַלְּוִיִם", "הַמְסַיְיעִין", "בְּבֵית", "הַגְּרָנוֹת", "אֵין", "לָהֶן", "לֹא", "תְרוּמָה", "וְלֹא", "מַעְשֵׂר", "וְאִם", "נָתַן", "הֲרֵי", "זֶה", "חִלּוּל", "שֶׁנֶּאֱמַר", "וְלֹא", "יְחַלְלוּ", "אֶת", "קָדְשֵׁי", "בְּנֵי", "יִשְׂרָאֵל", "וְהֵן", "מְחַלְלִין", "אוֹתָן", "יוֹתֵר", "מִיכֵּן", "אָמְרוּ", "תְּרוּמָתָן", "אֵינָהּ", "תְרוּמָה", "וּמַעְשְׂרוֹתָן", "אֵינָן", "מַעְשְׂרוֹת", "וְהֶקְדֵּישָׁן", "אֵינָן", "הֶקְדֵּשׁ", "וַעֲלֵיהֶן", "הַכָּתוּב", "אוֹמֵר", "רָאשֶׁיהָ", "בְּשׁוֹחַד", "יִשְׁפּוֹטוּ", "וְכֹהֲנֶיהָ", "בִּמְחִיר", "יָבוֹאוּ.", "הַמָּקוֹם", "מֵבִיא", "עֲלֵיהֶן", "שָׁלֹשׁ", "פּוּרְעָנִיּוֹת.", "הַהוּא", "דִּכְתִיב", "לָכֵן", "בִּגְלַלְכֶם", "צִיּוֹן", "שָׂדֶה", "תֵּחָרֵשׁ", "וגו׳."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution7.drop 2).take 2 = ["רִבּי", "זְעִירָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 8).take 3 = ["דְּרִבִּי", "יוֹסֵי", "אָמַר"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution7.drop 13).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rav-aha» then decide ((attribution7.drop 16).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution7.drop 24).take 4 = ["דְּרִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 38).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem criterion (a d : Prop) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rebbi-yose-b-rebbu-abun» a True d ∧ ¬test «rebbi-yose-b-rebbu-abun» a False d ↔ d ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a s : Prop) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «rebbi-yose-b-rebbu-abun» a s True ↔ test «rebbi-yose-b-rebbu-abun» a s False) ↔ a ∨ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AppearanceOrDesecration
