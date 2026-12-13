import VerifiedTalmud.Catalog
/-! 5:4:9. For the initial ownership and location rules, take the leaven to be in Jerusalem. The wider test alone succeeds when exactly one status holds or both hold outside the courtyard. The later window case is separate. Moving leaven from elsewhere in Jerusalem to the courtyard cannot change the wider test. It changes the narrow test exactly for a slaughterer who belongs to the group. -/
namespace Talmud.YohananAndTheOwnersOfLeaven
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "עַד", "שֶׁיְּהֵא", "לַשּׁוֹחֵט", "לְאֶחָד", "מִבְּנֵי", "חֲבוּרָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לַשּׁוֹחֵט", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "מִבְּנֵי", "חֲבוּרָה.", "לְאֶחָד", "מִבְּנֵי", "חֲבוּרָה", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "שׁוֹחֵט.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֲפִילוּ", "נָתוּן", "עִמּוֹ", "בִירושָׁלֵם.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "עַד", "שֶׁיְּהֵא", "נָתוּן", "עִמּוֹ", "בָעֲזָרָה.", "דֵּין", "כְדַעְתֵּיהּ", "וְדֵין", "כְדַעְתֵּיהּ.", "דְּאִיתְפַּלְּגוֹן.", "שְׁנֵי", "יָמִים", "טוֹבִים", "שֶׁלְגָּלִיוֹת.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מְקַבְּלִין", "הַתְרָיָיה", "עַל", "סָפֵק.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵין", "מְקַבְּלִין", "הַתְרָיָיה", "עַל", "סָפֵק.", "הַכֹל", "מוֹדִין", "שֶׁאִם", "הָיָה", "נָתוּן", "כְּנֶגְדּוֹ", "בַחַלּוֹן", "בִּירושָׁלֵם.", "מָאן", "דְּאָמַר.", "סָפֵק.", "וַודַּאי.", "מָאן", "דְּאָמַר.", "בָּעֲזָרָה.", "בִּירוּשָׁלֵם", "הוּא."]

def narrow (sl member court : Bool) := sl && member && court
def broad (sl member city : Bool) := (sl || member) && city

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (s m c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["לַשּׁוֹחֵט", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "מִבְּנֵי", "חֲבוּרָה."] ∧
     (words.drop 21).take 8 = ["לְאֶחָד", "מִבְּנֵי", "חֲבוּרָה", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "שׁוֹחֵט."] ∧
     (words.drop 41).take 5 = ["עַד", "שֶׁיְּהֵא", "נָתוּן", "עִמּוֹ", "בָעֲזָרָה."]) ∧
    ((broad s m true = true ∧ narrow s m c = false) ↔ s ≠ m ∨ (s = true ∧ m = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases c <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 4 = ["אֲפִילוּ", "נָתוּן", "עִמּוֹ", "בִירושָׁלֵם."] ∧
     (words.drop 41).take 5 = ["עַד", "שֶׁיְּהֵא", "נָתוּן", "עִמּוֹ", "בָעֲזָרָה."]) ∧
    ((narrow s m false ≠ narrow s m true ↔ s = true ∧ m = true) ∧ (narrow s m true = true → broad s m true = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.YohananAndTheOwnersOfLeaven
