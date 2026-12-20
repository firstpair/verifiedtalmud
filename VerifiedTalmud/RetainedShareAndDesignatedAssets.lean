import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheseProperties
/-! 5:3:1, 5:3:2. Extend the prior test of the joint report about these possessions to both changes of owner. The patronymic ben Ḥanina is bracketed. Keep the asset itself unchanged and test the two simple formulas. Express the three examples in twelfths. The quarter is attained and no smaller example is listed. No conclusion about other fractions follows. -/
namespace Talmud.RetainedShareAndDesignatedAssets
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "וְיֵשׁ", "לוֹ", "מֶרְחָץ", "וּבֵית", "הַבַּד", "מוּשְׂכָּרִים", "בָּעִיר", "אִם", "יֵשׁ", "לוֹ", "בָהֶן", "תְּפִיסַת", "יָד", "אָסוּר", "אֵין", "לוֹ", "בָהֶן", "תְּפִיסַת", "יָד", "מוּתָּר.", "הָאוֹמֵר", "לַחֲבֵירוֹ", "קוֹנָם", "לְבֵיתָךְ", "שֶׁאֲנִי", "נִכְנָס", "וְשָׂדָךְ", "שֶׁאֲנִי", "לוֹקֵחַ", "מֵת", "אוֹ", "מְכָרָן", "לְאַחֵר", "מוּתָּר.", "קוֹנָם", "לְבַיִת", "זֶה", "שֶׁאֲנִי", "נִכְנָס", "שָׂדֶה", "זוֹ", "שֶׁאֲנִי", "לוֹקֵחַ", "מֵת", "אוֹ", "מְכָרָן", "לְאַחֵר", "אָסוּר."]
def paragraph2 : List String := ["הלכה:", "כָּמָּה", "הִיא", "תְפִיסַת", "יָד.", "לְמַחֲצִית", "וְלִשְׁלִישׁ", "וְלִרְבִיעַ."]
def context5s3p3 : List String := ["בֵּיתָךְ", "זֶה.", "מִשֵּׁם", "מַה", "אַתָּה", "תוֹפְשׂוֹ.", "מִשֵּׁם", "בֵּיתָךְ", "זֶה.", "נָפַל", "וּבְנָאוֹ", "הוּא.", "לֵית", "לֵיהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הָאוֹמֵר", "לְיוֹרְשָׁיו.", "תְּנוּ", "בֵית", "חַתְנוּת", "לִבְנוֹ", "אוֹ", "בֵית", "אַרְמְלוּת", "לְבִתּוֹ.", "וְנָפַל.", "יוֹרְשִׁין", "חַיָיבִין", "לִבְנוֹתוֹ.", "תַּמָּן", "תַּנִּינָן.", "הָאוֹמֵר", "לִבְנוֹ.", "קוֹנָם", "שֶׁאַתְּ", "נֶהֱנֶה", "לִי.", "אִם", "מֵת", "יִירָשֶׁנּוּ.", "בְּחַיַּי", "וּבְמוֹתִי.", "מֵת", "לֹא", "יִירָשֶׁנּוּ.", "[וְהָתַנֵּי.", "בְּחַיַּי.", "אִם", "מֵת", "יִירָשֶׁנּוּ.", "בְּמוֹתִי.", "אִם", "מֵת", "יִירָשֶׁנּוּ.]", "מַה", "בֵין", "לָהוּא", "דְאָמַר", "חָדָא", "חָדָא", "לָהוּא", "דְאָמַר", "תְּרֵיי", "תְּרֵיי.", "רַב", "יִרְמְיָה", "וְרִבִּי", "יוֹסֵי", "[בֵּן", "חֲנִינָה]", "תְּרֵיהוֹן", "אָמְרִין.", "קוֹנָם", "הֲנָיַית", "נְכָסַיי", "אֵילּוּ", "עָלַי", "בְחַיַּי", "וּבְמוֹתִי.", "מִכֵּיוָן", "שֶׁאָמַר.", "אֵילּוּ.", "אָסְרָן", "עָלָיו", "בֵּין", "בַּחַיִים", "בֵּין", "לְאַחַר", "מִיתָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תַּנִּינָן", "בִּנְדָרִים", "מַה", "דְלֹא", "תַנִּינָן", "בִּשְׁבוּעוֹת.", "קוֹנָם", "לְבֵיתָךְ", "שֶׁאֵינִי", "נִכְנָס.", "שָׂדָךְ", "שֶׁאֵינִי", "לוֹקֵחַ.", "מֵת", "אוֹ", "שֶׁמְּכָרוֹ", "לְאַחֵר", "מוּתָּר.", "לְבַיִת", "זֶה", "שֶׁאֵינִי", "נִכְנָס.", "שָׂדֶה", "זוֹ", "שֶׁאֵינִי", "לוֹקֵחַ.", "מֵת", "אוֹ", "שֶׁמְּכָרוֹ", "לְאַחֵר", "אָסוּר.", "מִפְּנֵי", "שֶׁאָמַר.", "זֶה.", "הָא", "לֹא", "אָמַר.", "זֶה.", "אֲסָרוֹ", "עָלָיו", "בֵּין", "בַּחַיִּים", "בֵּין", "לְאַחַר", "מִיתָה."]
def words : List String := paragraph1 ++ paragraph2

def barred (fixed sold died : Prop) := fixed ∨ (¬sold ∧ ¬died)
def listed (twelfths : Nat) := twelfths = 6 ∨ twelfths = 4 ∨ twelfths = 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeya-these-properties» then decide ((context5s3p3.drop 66).take 2 = ["רַב", "יִרְמְיָה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context5s3p3.drop 68).take 4 = ["וְרִבִּי", "יוֹסֵי", "[בֵּן", "חֲנִינָה]"]) else
  false

theorem changeOfOwner (f s d : Prop) :
    (inPassage «rav-yirmeya-these-properties» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context5s3p3.drop 83).take 8 = ["אֵילּוּ.", "אָסְרָן", "עָלָיו", "בֵּין", "בַּחַיִים", "בֵּין", "לְאַחַר", "מִיתָה."] ∧
     (words.drop 26).take 12 = ["קוֹנָם", "לְבֵיתָךְ", "שֶׁאֲנִי", "נִכְנָס", "וְשָׂדָךְ", "שֶׁאֲנִי", "לוֹקֵחַ", "מֵת", "אוֹ", "מְכָרָן", "לְאַחֵר", "מוּתָּר."] ∧
     (words.drop 38).take 14 = ["קוֹנָם", "לְבַיִת", "זֶה", "שֶׁאֲנִי", "נִכְנָס", "שָׂדֶה", "זוֹ", "שֶׁאֲנִי", "לוֹקֵחַ", "מֵת", "אוֹ", "מְכָרָן", "לְאַחֵר", "אָסוּר."]) ∧
    ((barred f s d ↔ TheseProperties.test «rabbi-yose-b-chanina» f (¬s ∧ ¬d)) ∧ ((barred True s d ∧ ¬barred False s d) ↔ s ∨ d)) := by
  refine ⟨by decide, ?_⟩
  simp [barred, TheseProperties.test] <;> grind

theorem examplesOfInterest (t : Nat) :
    ((words.drop 57).take 3 = ["לְמַחֲצִית", "וְלִשְׁלִישׁ", "וְלִרְבִיעַ."]) ∧
    (listed 3 ∧ (listed t → 3 ≤ t ∧ t ≤ 6 ∧ (t = 3 ↔ t < 4))) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

end Talmud.RetainedShareAndDesignatedAssets
