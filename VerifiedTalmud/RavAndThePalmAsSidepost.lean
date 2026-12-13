import VerifiedTalmud.Catalog
/-! 1:4:4. Rav’s later permission can differ from a decision based solely on the beam precisely when the beam is gone and the palm still serves as a sidepost. With the beam already absent, taking away the palm eliminates the remaining basis for carrying. With a valid beam the same change would not have that effect. -/
namespace Talmud.RavAndThePalmAsSidepost
open Catalog

def words : List String := ["דְּרִבִּי", "חִינְנָא", "לֹא", "אָמַר", "כֵּן.", "אֶלָּא", "רַב", "אֲזַל", "לְחַד", "אֲתַר.", "חֲמָה", "חַד", "מָבוֹי", "שֶׁנִּיטַּל", "קוֹרָתוֹ", "וְאָסַר", "לָהּ.", "אֲמַר", "לֵיהּ", "רַב", "חוּנָה.", "דִּיקְלָא", "קָאִים.", "אֲמַר", "לֵיהּ", "רַב.", "עֵינוֹי", "דְרַב", "חוּנָא", "גְבַהּ.", "וְעֵינוֹי", "דְרַב", "לֵית", "אִינּוּן", "גְּבַהּ.", "אֶלָּא", "הַרֵינִי", "אוֹסֵר", "לָהֶן", "מִשׁוּם", "קוֹרָה.", "וּלְשַׁבָּת", "הַבָּאָה", "אֲנִי", "מַתִּיר", "לָהֶן", "מִשּׁוּם", "לֶחִי.", "שֶׁיִהְיוּ", "יוֹדְעִין", "שֶׁאִם", "יִינָּטֵל", "הַדֶּקֶל", "שֶׁהוּא", "אָסוּר", "לְטַלְטֵל.", "אִית", "דְּבָעֵי", "מֵימַר.", "דְּלָא", "יְהַוּוּן", "סָבְרִין", "כְּרִבִּי", "יוּדָה.", "דְּתַנִּינָן", "תַּמָּן.", "אֵיזֶהוּ", "קַרְפֵּף.", "כָּל", "שֶׁהוּא", "סָמוּךְ", "לָעִיר.", "דִּבְרֵי", "רַבִּי", "יְהוּדָה.", "וְהָכָא", "הוּא", "אוֹמֵר", "אָכֵן.", "אָמַר", "רִבִּי", "מָנָא.", "כְּבֵית", "דִּירָה", "עֲבַד", "לָהּ", "רִבִּי", "יוּדָה."]

def laterPermission (beam palm : Bool) := beam || palm

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רַב"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["רַב", "חוּנָה."]) else
  false

theorem textualCase (b p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 35).take 6 = ["אֶלָּא", "הַרֵינִי", "אוֹסֵר", "לָהֶן", "מִשׁוּם", "קוֹרָה."] ∧
     (words.drop 41).take 7 = ["וּלְשַׁבָּת", "הַבָּאָה", "אֲנִי", "מַתִּיר", "לָהֶן", "מִשּׁוּם", "לֶחִי."]) ∧
    (laterPermission b p ≠ b ↔ b = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 48).take 8 = ["שֶׁיִהְיוּ", "יוֹדְעִין", "שֶׁאִם", "יִינָּטֵל", "הַדֶּקֶל", "שֶׁהוּא", "אָסוּר", "לְטַלְטֵל."]) ∧
    (laterPermission b true ≠ laterPermission b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavAndThePalmAsSidepost
