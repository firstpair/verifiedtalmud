import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7:4:1, 7:4:3. Separate the two textual positions named by the repeated demonstrative from the legal rationale discussed by Yoshiah and Yonatan. Count roles only. Either axis gives the same count. Rav assigns the expressions to different axes. Encode the two readings as disjoint pairs of positions. Even interchanging the referents within a pair cannot change the axis. -/
namespace Talmud.TwoWordingsForOppositeDirections
open Catalog

def paragraph1 : List String := ["משנה:", "מִצְוַת", "הַנֶּחֱנָקִין", "הָיוּ", "מְשַׁקְּעִין", "אוֹתוֹ", "בַּזֶּבֶל", "עַד", "אַרְכּוּבּוֹתָיו.", "וְנוֹתְנִין", "סוּדָרִין", "קָשָׁה", "לְתוֹךְ", "הָרַכָּה", "וְכוֹרֵךְ", "עַל", "צַוָּארוֹ.", "זֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "וְזֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "עַד", "שֶׁנַּפְשׁוֹ", "יוֹצְאָה:"]
def paragraph3 : List String := ["אָמַרְתָּ.", "סֵדֶר", "חֶנֶק", "כָּךְ", "הוּא.", "זֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "וְזֶה", "מוֹשֵׁךְ", "אֶצְלוֹ.", "כַּהֲנָא", "בְעָא", "קוֹמֵי", "רַב.", "תַּמָּן", "אַתָּ", "מַר.", "זֶה", "מוֹשֵׁךְ", "הֵילָךְ", "וְזֶה", "מוֹשֵׁךְ", "הֵילָךְ.", "וָכָא", "אַתָּ", "מַר.", "זֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "וְזֶה", "מוֹשֵׁךְ", "אֶצְלוֹ.", "אָמַר", "לֵיהּ.", "תַּמָּן", "זֶה", "מִלְּפָנָיו", "וְזֶה", "מִלְּאַחָרָיו.", "בְּרַם", "הָכָא", "דֵּין", "מִן", "דֵּין", "סִיטְרָא", "וְדֵין", "מִן", "דֵּין", "סִיטְרָא."]
def context7s4p2 : List String := ["הלכה:", "מִצְוַת", "הַנֶּחֱנָקִין", "כול׳.", "חֶנֶק", "לֵית", "מַשְׁכַּח.", "אָמְרָת.", "הֲרֵי", "זוֹ", "מִיתָה", "בַתּוֹרָה.", "וְכָל", "מִיתָה", "שֶׁנֶּאֶמְרָה", "בַתּוֹרָה", "סְתָם", "אֵין", "אַתְּ", "רַשַּׁאי", "לְמוֹשְׁכָהּ", "לְהַחֲמִיר", "עָלֶיהָ", "אֶלָּא", "לָהָקֵל", "עָלֶיהָ.", "דִּבְרֵי", "רִבִּי", "יֹאשִׁיָּה.", "אָמַר", "לוֹ", "רִבִּי", "יוֹנָתָן.", "לֹא", "מִפְּנֵי", "שֶׁהִיא", "קַלָּה", "אֶלָּא", "שֶׁנֶּאֶמְרָה", "סְתָם.", "וְכָל", "מִיתָה", "שֶׁנֶּאֶמְרָה", "סְתָם", "אֵי", "אַתָּה", "רַשַּׁאי", "לְהַחֲמִיר", "עָלֶיהָ", "אֶלָּא", "לָהָקֵל", "עָלֶיהָ.", "תָּלוּ", "אוֹתוֹ", "בַּחֶנֶק."]
def words : List String := paragraph1 ++ paragraph3

inductive Axis where
  | longitudinal | lateral
  deriving DecidableEq
def participant (a : Axis) (other : Bool) : Nat :=
  (if a = .lateral then 2 else 0) + (if other then 1 else 0)
def sharedWords (a : Axis) := [participant a false, participant a true].length

def inPassage (p : Person) : Bool :=
  if p = «kahana-unspecified-yerushalmi» then decide ((words.drop 37).take 2 = ["כַּהֲנָא", "בְעָא"]) else
  if p = «rav» then decide ((words.drop 39).take 2 = ["קוֹמֵי", "רַב."]) else
  if p = «rabbi-yoshiah» then decide ((context7s4p2.drop 26).take 3 = ["דִּבְרֵי", "רִבִּי", "יֹאשִׁיָּה."]) else
  if p = «rabbi-yonatan» then decide ((context7s4p2.drop 29).take 4 = ["אָמַר", "לוֹ", "רִבִּי", "יוֹנָתָן."]) else
  false

theorem twoVoices :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 17).take 6 = ["זֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "וְזֶה", "מוֹשֵׁךְ", "אֶצְלוֹ"]) ∧
    (sharedWords .longitudinal = sharedWords .lateral ∧ sharedWords .lateral = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoAxes (a b : Bool) :
    (inPassage «kahana-unspecified-yerushalmi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 41).take 9 = ["תַּמָּן", "אַתָּ", "מַר.", "זֶה", "מוֹשֵׁךְ", "הֵילָךְ", "וְזֶה", "מוֹשֵׁךְ", "הֵילָךְ."] ∧
     (words.drop 50).take 9 = ["וָכָא", "אַתָּ", "מַר.", "זֶה", "מוֹשֵׁךְ", "אֶצְלוֹ", "וְזֶה", "מוֹשֵׁךְ", "אֶצְלוֹ."] ∧
     (words.drop 61).take 15 = ["תַּמָּן", "זֶה", "מִלְּפָנָיו", "וְזֶה", "מִלְּאַחָרָיו.", "בְּרַם", "הָכָא", "דֵּין", "מִן", "דֵּין", "סִיטְרָא", "וְדֵין", "מִן", "דֵּין", "סִיטְרָא."]) ∧
    (participant .longitudinal a ≠ participant .lateral b ∧ participant .lateral a ≠ participant .lateral (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoWordingsForOppositeDirections
