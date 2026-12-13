import VerifiedTalmud.Catalog
/-! 5:1:12. Following Rabbi Yose’s proposed reconciliation, assign the test for contact with the hollow to a past act and the dough test to prospective action. Changing only the time classification matters exactly when the contact reports differ. If contact in the hollow always implies contact with the dough, the prospective test is at least as restrictive. It alone rules the case out when contact occurs elsewhere in the dough. The inclusion is an explicit assumption. -/
namespace Talmud.YoseAndTheTwoContactTests
open Catalog

def words : List String := ["מִילְתֵיהּ", "דְּחִזְקִיָּה", "אָמְרָה", "בִּלְבַד", "שֶׁלֹּא", "תְהֵא", "כְבֵיצָה", "טְמֵיאָה", "נוֹגַעַת", "בְּגוּמָא.", "מִילְתֵיהּ", "דְּרִבִּי", "יוֹחָנָן", "אָמְרָה", "וּבִּלְבַד", "שֶׁלֹּא", "תְהֵא", "כְבֵיצָה", "טְמֵיאָה", "נוֹגַעַת", "בְּעִיסָּה.", "אָמַר", "רִבִּי", "יוֹסֵי", "לְרִבִּי", "יִרְמְיָה", "לֹא", "מִסְתַּבְּרָא", "מַה", "דְאָמַר", "חִזְקִיָּה", "לְשֶׁעָבַר.", "מִן", "דְאָמַר", "רִבִּי", "יוֹחָנָן", "לָבֹא.", "אָמַר", "לֵיהּ", "וְאוּף", "נָא", "סָבַר", "כֵּן.", "וְאֵי", "זוֹ", "הִיא", "גוּמָא", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְשֵׁם", "רִבִּי", "יוֹנָה", "תִּיפְתָּר", "שֶׁגִּיבֵּל", "אַחַת", "בִּשְׁבַע", "עֶשְׂרֵה", "וְאַתְיָא", "בְעִיסַּת", "סְאָתַיִם."]

def allowed (before hollow dough : Bool) := if before then !hollow else !dough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 22).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 2 = ["לְרִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 51).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rabbi-yonah» then decide ((words.drop 57).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 4).take 6 = ["שֶׁלֹּא", "תְהֵא", "כְבֵיצָה", "טְמֵיאָה", "נוֹגַעַת", "בְּגוּמָא."] ∧
     (words.drop 15).take 6 = ["שֶׁלֹּא", "תְהֵא", "כְבֵיצָה", "טְמֵיאָה", "נוֹגַעַת", "בְּעִיסָּה."] ∧
     (words.drop 28).take 4 = ["מַה", "דְאָמַר", "חִזְקִיָּה", "לְשֶׁעָבַר."] ∧
     (words.drop 32).take 5 = ["מִן", "דְאָמַר", "רִבִּי", "יוֹחָנָן", "לָבֹא."]) ∧
    (allowed true h d ≠ allowed false h d ↔ h ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 37).take 6 = ["אָמַר", "לֵיהּ", "וְאוּף", "נָא", "סָבַר", "כֵּן."] ∧
     (words.drop 43).take 8 = ["וְאֵי", "זוֹ", "הִיא", "גוּמָא", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן."]) ∧
    ((h = true → d = true) → ((allowed false h d = true → allowed true h d = true) ∧ (allowed true h d ≠ allowed false h d ↔ h = false ∧ d = true))) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.YoseAndTheTwoContactTests
