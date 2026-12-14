import VerifiedTalmud.Catalog
/-! 6:1:13–14. “Take, bless” concerns the bread; “give bran to the oxen” does not. The flags are the two foods he names. -/
namespace Talmud.SpeechBetweenBlessingAndEating
open Catalog

def paragraph13 : List String := ["תַּנִּי", "הַמְבָרֵךְ", "פּוֹשֵׁט", "יָדוֹ", "תְחִילָּה", "אֶלָּא", "אִם", "רָצָה", "לַחֲלוֹק", "לוֹ", "כָּבוֹד", "לְרַבּוֹ", "אוֹ", "לְמִי", "שֶׁגָּדוֹל", "מִמֶּנּוּ", "בַּתּוֹרָה", "הָ‍רְשׁוּת", "בְּיָדוֹ.", "רַב", "כַּד", "הֲוָה", "קְצִי", "הֲוָה", "טְעִים", "בִּשְׂמָאלֵיהּ", "וּמַפְלִיג", "בִּימִינֵיהּ.", "רַב", "הוּנָא", "אֲמַר", "אֲהֵן", "דָּמַר", "סַב", "בְרִיךְ", "סַב", "בְרִיךְ", "אֵין", "בּוֹ", "מִשּׁוּם", "הֶפְסֵק", "בְּרָכָה.", "הַב", "אַחֲוָונָא", "לְתוֹרָיָיא", "יֵשׁ", "בּוֹ", "מִשּׁוּם", "הֶפְסֵק", "בְּרָכָה."]
def paragraph14 : List String := ["רַב", "הוּנָא", "אָמַר", "הֲדָא", "שְׁתִיתָא", "וַהֲדָא", "מוֹרֶתָּא", "שְׁחִיקְתָּא", "אוֹמֵר", "עָלָיו", "שֶׁהַכֹּל", "נִהְיֶה", "בִדְבָרוֹ."]

def words : List String := paragraph13 ++ paragraph14
abbrev interrupts (spoke aboutTheBread : Bool) := spoke && !aboutTheBread
abbrev saysShehakol (shatita groundMorta : Bool) := shatita || groundMorta

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 19).take 2 = ["רַב", "כַּד"]) else
  if p = «rav-huna» then decide ((words.drop 50).take 4 = ["רַב", "הוּנָא", "אָמַר", "הֲדָא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 35).take 7 = ["סַב", "בְרִיךְ", "אֵין", "בּוֹ", "מִשּׁוּם", "הֶפְסֵק", "בְּרָכָה."] ∧
     (words.drop 45).take 5 = ["יֵשׁ", "בּוֹ", "מִשּׁוּם", "הֶפְסֵק", "בְּרָכָה."]) ∧
    (interrupts true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 58).take 5 = ["אוֹמֵר", "עָלָיו", "שֶׁהַכֹּל", "נִהְיֶה", "בִדְבָרוֹ."]) ∧
    (saysShehakol s m = true ↔ (s = true ∨ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.SpeechBetweenBlessingAndEating
