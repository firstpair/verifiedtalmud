import VerifiedTalmud.Catalog
/-! 1:7:4. The answer distinguishes wording in the command from wording in the account of growth. Looking anywhere in the narrative gives a different test only if the phrase occurs solely in the outcome. On the distinction drawn in the passage, adding an outcome as in Rabbi Pinḥas’s explanation cannot alter the wording test. Moving the phrase into the command would change it. -/
namespace Talmud.KilayimCommandAndGrowth
open Catalog

def words : List String := ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "לָעְזָר", "מוּתָּר", "הוּא", "גוֹי", "לִזְרוֹעַ", "וְלִלְבּוֹשׁ", "כִּלְאַיִם", "אֲבָל", "לֹא", "לְהַרְבִּיעַ", "בְּהֶמְתּוֹ", "כִלְאַיִם", "וְלֹא", "לְהַרְכִּיב", "אִילָנֵי", "כִלְאַיִם.", "לָמָּה", "מִפְּנֵי", "שֶׁכָּתוּב", "בָּהֶן", "לְמִינֵיהֶן.", "וַהֲרֵי", "דְשָׁאִין", "כְּתִיב", "בָּהֶן", "לְמִינֵיהֶן.", "אֵין", "כְּתִיב", "בְּצִיוֻּי", "אֶלָּא", "בְהוֹצָאָה.", "וְאִם", "כֵּן", "לָמָּה", "נִתְקַלְלָה", "הָאָרֶץ.", "רִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם", "אָמַר", "עַל", "יְדֵי", "שֶׁעָבְרָה", "עַל", "גְּזֵירוֹתָיו", "שֶׁל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "תַּדְשֶׁא", "הָאָרֶץ", "דֶּשֶׁא", "עֵשֶׂב", "מִזְרִיעַ", "זֶרַע", "וְהִיא", "לֹא", "עָשְׂתָ", "אֶלָּא", "וַתּוֹצֵא", "הָאָרֶץ", "דֶּשֶׁא", "עֵשֶׂב", "מַזְרִיעַ", "זֶרַע", "לְמִינֵהוּ.", "רִבִּי", "פִינְחָס", "אָמַר", "שָׂמְחָה", "בְצִיווּיֶהָ", "וְהוֹסִיפָה", "אִילָנֵי", "סְרָק.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָן", "בַּר", "שָׁלוֹם", "יָפֶה", "נִתְקַלְלָה", "הָאָרֶץ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "פִינְחָס", "לָמָּה", "נִתְקַלְלָה", "הָאָרֶץ.", "כְּאִינַשׁ", "דַּאֲמַר", "לִיט", "בִּיזָא", "דְּכֵן", "אַיְינִיק.", "וְאַתְיָא", "כַּיי", "רִבִּי", "נָתָן", "שְׁלֹשָׁה", "נִכְנְסוּ", "לְדִין", "וְאַרְבָּעָה", "יָצְאוּ", "מְקוּלָּלִין.", "אֲרוּרָה", "הָאֲדָמָה", "בַּעֲבוּרֶךָ."]

def commandTest (inCommand _inOutcome : Bool) := inCommand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 70).take 2 = ["רִבִּי", "פִינְחָס"]) else
  false

theorem textualCase (c o : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 19).take 5 = ["לָמָּה", "מִפְּנֵי", "שֶׁכָּתוּב", "בָּהֶן", "לְמִינֵיהֶן."] ∧
     (words.drop 24).take 10 = ["וַהֲרֵי", "דְשָׁאִין", "כְּתִיב", "בָּהֶן", "לְמִינֵיהֶן.", "אֵין", "כְּתִיב", "בְּצִיוֻּי", "אֶלָּא", "בְהוֹצָאָה."]) ∧
    (commandTest c o ≠ (c || o) ↔ c = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 29).take 5 = ["אֵין", "כְּתִיב", "בְּצִיוֻּי", "אֶלָּא", "בְהוֹצָאָה."] ∧
     (words.drop 70).take 8 = ["רִבִּי", "פִינְחָס", "אָמַר", "שָׂמְחָה", "בְצִיווּיֶהָ", "וְהוֹסִיפָה", "אִילָנֵי", "סְרָק."]) ∧
    (commandTest c true = commandTest c false ∧ commandTest true c ≠ commandTest false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KilayimCommandAndGrowth
