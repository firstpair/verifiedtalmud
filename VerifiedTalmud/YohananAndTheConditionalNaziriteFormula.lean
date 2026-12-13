import VerifiedTalmud.Catalog
/-! 1:1:3. The Torah-reading example isolates intention. Even a recognized expression changes the result only where the speaker means to undertake the vow. In the proposed conditional formulation, recognition of either of two candidate expressions suffices. Adding the second changes the outcome precisely when the first fails and the second succeeds under an intended vow. -/
namespace Talmud.YohananAndTheConditionalNaziriteFormula
open Catalog

def words : List String := ["תַּנֵּי.", "כָּל", "כִּינּוּיֵי", "נְזִירוּת", "כַּנְּזִירוּת", "וְלוֹקִין", "עֲלֵיהֶן.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "אֵין", "לוֹקִין", "עַל", "הָאִיסָּרוֹת.", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהוּא", "לוֹקֶה.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "אֵינוֹ", "מֵבִיא", "קָרְבָּן.", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהוּא", "לוֹקֶה.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "יוּדָה", "אָמַר.", "סְפֵק", "נְזִירוּת", "מוּתָּר.", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהוּא", "לוֹקֶה.", "מָה", "נָן", "קַיָימִין.", "אִם", "בְּמִתְכַּוֵּין", "לִיזוֹר.", "אֲפִילוּ", "אָמַר.", "שֶׁאַזְכִּיר", "פַּת", "אֱהֵא", "נָזִיר.", "נָזִיר.", "אִם", "בְּשֶׁאֵינוֹ", "מִתְכַּוֵּין", "לִיזוֹר.", "אַף", "עַל", "גַּב", "שֶׁהוֹצִיא", "נְזִירוּת", "מִפִּיו", "לֹא", "יְהֵא", "נָזִיר.", "כָּךְ", "אִם", "הָיָה", "קוֹרֵא", "בַתּוֹרָה", "וְהִזְכִּיר", "נָזִיר", "נָזִיק.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין.", "בְּאוֹמֵר.", "אֶחָד", "מִכָּל", "הַלְּשׁוֹנוֹת", "הַלָּלוּ", "נָזַרְתִּי.", "אִם", "תּוֹפֵשׂ", "אֶחָד", "מֵהֶן", "נְזִירוּת", "תָּחוּל", "עָלָיו", "נְזִירוּת.", "וְאִם", "לָאו", "לֹא", "תָּחוּל", "עָלָיו", "נְזִירוּת.", "אָמַר", "לוֹ.", "שְׁמוֹר", "וְשָׁמַעְתָּ."]

def binds (intent recognized : Bool) := intent && recognized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["דְּרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 4 = ["אִם", "בְּשֶׁאֵינוֹ", "מִתְכַּוֵּין", "לִיזוֹר."] ∧
     (words.drop 76).take 8 = ["כָּךְ", "אִם", "הָיָה", "קוֹרֵא", "בַתּוֹרָה", "וְהִזְכִּיר", "נָזִיר", "נָזִיק."]) ∧
    (binds i true ≠ binds i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 89).take 5 = ["אֶחָד", "מִכָּל", "הַלְּשׁוֹנוֹת", "הַלָּלוּ", "נָזַרְתִּי."] ∧
     (words.drop 94).take 14 = ["אִם", "תּוֹפֵשׂ", "אֶחָד", "מֵהֶן", "נְזִירוּת", "תָּחוּל", "עָלָיו", "נְזִירוּת.", "וְאִם", "לָאו", "לֹא", "תָּחוּל", "עָלָיו", "נְזִירוּת."]) ∧
    (binds i (a || b) ≠ binds i a ↔ i = true ∧ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases b <;> decide

end Talmud.YohananAndTheConditionalNaziriteFormula
