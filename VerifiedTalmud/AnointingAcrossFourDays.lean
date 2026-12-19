import VerifiedTalmud.Catalog
/-! 9:4:1–2. Take the comparison to drinking as stated and the verse as a reminder. Under the following teaching, anointing on Yom Kippur is prohibited in either case. Shabbat allows both cases in this teaching. Yom Kippur permits neither. Only the Ninth of Av and a public fast distinguish anointing for pleasure. -/
namespace Talmud.AnointingAcrossFourDays
open Catalog

def paragraph1 : List String := ["משנה:", "מִנַּיִין", "לְסִיכָה", "שֶׁהִיא", "כַשְּׁתִיָיה", "בְּיוֹם", "הַכִּפּוּרִים.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "רְאָיָה", "לַדָּבָר", "זֵכֶר", "לַדָּבָר.", "שֶׁנֶּאֱמַר", "וַתָּבוֹא", "כַמַּיִם", "בְּקִרְבּוֹ", "וְכַשֶּׁמֶן", "בְּעַצְמוֹתָיו:"]
def paragraph2 : List String := ["הלכה:", "ד.", "מִנַּיִין", "לְסִיכָה", "כול׳.", "כְּהָדָא", "דְּתָנֵי.", "בַּשַּׁבָּת", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר.", "בְּיוֹם", "הַכִּיפּוּרִים", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "בֵּין", "סִיכָה", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "בְּתִשְׁעָה", "בְאַב", "וּבְתַעֲנִית", "צִיבּוּר", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג", "אָסוּר.", "שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר."]

def words : List String := paragraph1 ++ paragraph2
inductive Day where
  | sabbath | atonement | ninthAv | communalFast
  deriving DecidableEq
def allowed (d : Day) (pleasure : Bool) :=
  match d with
  | .sabbath => true
  | .atonement => false
  | _ => !pleasure

theorem textualCase (p : Bool) :
    ((words.drop 1).take 6 = ["מִנַּיִין", "לְסִיכָה", "שֶׁהִיא", "כַשְּׁתִיָיה", "בְּיוֹם", "הַכִּפּוּרִים."] ∧
     (words.drop 7).take 8 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "רְאָיָה", "לַדָּבָר", "זֵכֶר", "לַדָּבָר."]) ∧
    (allowed .atonement p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Day) :
    ((words.drop 28).take 5 = ["בַּשַּׁבָּת", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלְתַּעֲנוֹג"] ∧
     (words.drop 38).take 3 = ["בְּיוֹם", "הַכִּיפּוּרִים", "בֵּין"] ∧
     (words.drop 49).take 4 = ["בְּתִשְׁעָה", "בְאַב", "וּבְתַעֲנִית", "צִיבּוּר"] ∧
     (words.drop 57).take 3 = ["שֶׁאֵינָהּ", "שֶׁלְתַּעֲנוֹג", "מוּתָּר."]) ∧
    ((allowed d false ≠ allowed d true) ↔ d = .ninthAv ∨ d = .communalFast) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AnointingAcrossFourDays
