import VerifiedTalmud.Catalog
/-! 7:2:1. Assume a qualifying impurity. The parenthesized tent reading in the English for the small bone is left undecided. Some zero denotes readiness to begin a fresh count. None denotes that a listed prerequisite is outstanding. -/
namespace Talmud.TheNazirRestartsTheCount
open Catalog

def words : List String := ["משנה:", "עַל", "אֵילּוּ", "הַטֻּמְאוֹת", "הַנָּזִיר", "מְגַלֵּחַ.", "עַל", "הַמֵּת", "וְעַל", "כְּזַיִת", "מִן", "הַמֵּת", "וְעַל", "כְּזַיִת", "נֵצֶל", "וְעַל", "מְלֹא", "תַּרְוַוד", "רָקָב", "עַל", "הַשִּׁזְרָה", "וְעַל", "הַגּוּלְגּוֹלֶת", "וְעַל", "אֵבֶר", "מִן", "הַמֵּת", "וְעַל", "אֵבֶר", "מִן", "הַחַי", "שֶׁיֵּשׁ", "עֵלֵיהֶם", "בָּשָׂר", "כָּרָאוּי", "וְעַל", "חֲצִי", "קַב", "עֲצָמוֹת", "וְעַל", "חֲצִי", "לוֹג", "דָּם", "וְעַל", "מַגָּעָן", "וְעַל", "מַשָּׂאָן", "וְעַל", "אֲהִילָן.", "וְעַל", "עֶצֶם", "כִּשְׂעוֹרָה", "וְעַל", "מַגָּעוֹ", "וְעַל", "מַשָּׂאוֹ", "וְעַל", "אֲהִילוֹ", "עַל", "אֵילּוּ", "הַנָּזִיר", "מְגַלֵּחַ", "וּמַזֶּה", "בַּשְׁלִישִׁי", "וּבַשְּׁבִיעִי", "וְסוֹתֵר", "אֶת", "הַקּוֹדְמִים", "וְאֵינוֹ", "מַתְחִיל", "לִמְנוֹת", "עַד", "שֶׁיִּטְהַר", "וְיָבִיא", "אֶת", "קָרְבְּנוֹתָיו."]

abbrev sprinkle1130 (d : Nat) := d = 3 ∨ d = 7
def newCount1130 (_prior : Nat) (pure offerings : Bool) : Option Nat := if pure && offerings then some 0 else none

theorem textualCase (d : Nat) :
    ((words.drop 58).take 7 = ["עַל", "אֵילּוּ", "הַנָּזִיר", "מְגַלֵּחַ", "וּמַזֶּה", "בַּשְׁלִישִׁי", "וּבַשְּׁבִיעִי"]) ∧
    (sprinkle1130 d ∧ sprinkle1130 (d+4) ↔ d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sprinkle1130
  omega

theorem consequence (n : Nat) (p o : Bool) :
    ((words.drop 65).take 11 = ["וְסוֹתֵר", "אֶת", "הַקּוֹדְמִים", "וְאֵינוֹ", "מַתְחִיל", "לִמְנוֹת", "עַד", "שֶׁיִּטְהַר", "וְיָבִיא", "אֶת", "קָרְבְּנוֹתָיו."]) ∧
    (newCount1130 n p o = some 0 ↔ p = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> simp [newCount1130]

end Talmud.TheNazirRestartsTheCount
