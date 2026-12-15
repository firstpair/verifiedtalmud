import VerifiedTalmud.Catalog
/-! 3:1:1–2. The first flag marks the priest’s hand, the second the woman’s. The priest puts his hands under hers and waves it, so both hands are needed. If she has no hands, two priests wave in her stead. -/
namespace Talmud.WavingWithTheSuspectedWife
open Catalog

def paragraph1 : List String := ["משנה:", "הָיָה", "נוֹטֵל", "אֶת", "מִנְחָתָהּ", "מִתּוֹךְ", "כְּפִיפָה", "מִצְרִית", "וְנוֹתְנָהּ", "לְתוֹךְ", "כְּלִי", "שָׁרֵת", "וְנוֹתְנָהּ", "עַל", "יָדָהּ.", "וְכֹהֵן", "מֵנִיחַ", "יָדוֹ", "מִתַּחְתֶּיהָ", "וּמֵנִיפָהּ.", "הֵנִיף", "וְהִגִּישׁ", "קָמַץ", "וְהִקְטִיר.", "וְהַשְּׁאָר", "נֶאֱכָל", "לַכֹּהֲנִים."]
def paragraph2 : List String := ["הלכה:", "הָיָה", "נוֹטֵל", "אֶת", "מִנְחָתָהּ", "כול׳.", "כְּתִיב", "וְלָקַח", "הַכֹּהֵן", "מִיַּד", "הָאִשָּׁה", "אֶת", "מִנְחַת", "הַקְּנָאוֹת.", "וְכִי", "עַל", "יָדוֹ", "הוּא", "מֵנִיף.", "וְלֹא", "עַל", "יָדָהּ", "הוּא", "מֵנִיף.", "אֶלָּא", "מִיכָּן", "שֶׁהוּא", "נוֹטְלָהּ", "מִתּוֹךְ", "כְּלִי", "חוֹל", "וְנוֹתְנָהּ", "בִּכְלִי", "שָׁרֵת", "וְכֹהֵן", "מֵנִיחַ", "אֶת", "יָדוֹ", "תַחְתֶּיהָ", "וּמֵנִיפָהּ.", "וְאֵין", "הַדָּבָר", "כָאוּר.", "מֵבִיא", "מַפָּה.", "וְאֵינוֹ", "חוֹצֵץ.", "וּמֵבִיא", "כֹהֵן", "זָקֵן.", "וַאֲפִילוּ", "תֵימַר.", "יֶלֶד.", "שֶׂאֵין", "יֶצֶר", "הָרַע", "מָצוּי", "לְשָׁעָה.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "סוֹטָה", "גִידֶּמֶת", "שְׁנֵי", "כֹהֲנִים", "מֵנִיפִין", "עָל", "יָדֶיהָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev wave (priestHand womanHand : Bool) : Bool := priestHand && womanHand
abbrev priestsWaving (hasHands : Bool) : Nat := if hasHands then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 86).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 4 = ["וְכֹהֵן", "מֵנִיחַ", "יָדוֹ", "מִתַּחְתֶּיהָ"]) ∧
    (wave true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 88).take 4 = ["סוֹטָה", "גִידֶּמֶת", "שְׁנֵי", "כֹהֲנִים"]) ∧
    (priestsWaving false = 2 ∧ priestsWaving true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WavingWithTheSuspectedWife
