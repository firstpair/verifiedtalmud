import VerifiedTalmud.Catalog
/-! 4:3:6–8. The teaching forbids urging a person whom one knows will refuse. The acts are collecting, supporting the poor, visiting the sick, burying the dead, comforting mourners and taking in vessels. -/
namespace Talmud.WaysOfPeaceInAMixedTown
open Catalog

def paragraph6 : List String := ["תַּנִּי", "לֹא", "יְסָרֵב", "אָדָם", "בַּחֲבֵירוֹ", "לְאָרְחוֹ", "בְּשָׁעָה", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאֵינוֹ", "רוֹצֶה.", "וְלֹא", "יַרְבֶּה", "לוֹ", "בְתַקְרוֹבֶת", "בְּשָׁעָה", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאֵינוֹ", "מְקַבֵּל.", "מַהוּ", "בְתַקְרוֹבֶת", "יְדַע", "דְּהוּא", "רָחֵיץ", "וְהָא", "מַטְרַח", "עֲלוֹי.", "וּבִירוּשָׁלֵם", "הֲוָה", "מַפִּיךְ", "פִּילְכֵּיהּ", "דִּשְׂמָלָא", "לִימִינָא."]
def paragraph7 : List String := ["תַּנִּי", "אֵין", "מוֹלִיכִין", "לְבֵית", "הָאֵבֶל", "בִּכְלֵי", "זְכוּכִית", "צְבוּעָה", "מִפְּנֵי", "שֶׁהוּא", "טוֹעֲנוֹ", "טַעֲנַת", "חִנָּם."]
def paragraph8 : List String := ["תַּנִּי", "עִיר", "שֶׁיֵּשׁ", "בָּהּ", "גּוֹיִם", "וְיִשְׂרָאֵל", "הַגַּבָּיִּים", "גּוֹבִין", "מִשֶּׁל", "יִשְׂרָאֵל", "וּמִשֵּׁל", "גּוֹיִם", "וּמְפָרְנְסִין", "עֲנִיֵּי", "יִשְׂרָאֵל", "וַעֲנִיָּי", "גּוֹיִם", "וּמְבַקְּרִין", "חוֹלֵי", "יִשְׂרָאֵל", "וְחוֹלֵי", "גוֹיִם", "וְקוֹבְרִין", "מֵתֵי", "יִשְׂרָאֵל", "וּמֵתֵי", "גּוֹיִם.", "וּמְנַחֲמִין", "אֲבֵילֵי", "יִשְׂרָאֵל", "וַאֲבֵילֵי", "גּוֹיִם.", "וּמַכְנִיסִין", "כְּלֵי", "גּוֹיִם", "וּכְלֵי", "יִשְׂרָאֵל", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם."]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev improper (urges knowsUnwilling : Bool) := urges && knowsUnwilling
abbrev sharedActs : List String := ["גובין", "מפרנסין", "מבקרין", "קוברין", "מנחמין", "מכניסין"]

theorem textualCase (k : Bool) :
    ((words.drop 1).take 10 = ["לֹא", "יְסָרֵב", "אָדָם", "בַּחֲבֵירוֹ", "לְאָרְחוֹ", "בְּשָׁעָה", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאֵינוֹ", "רוֹצֶה."]) ∧
    (improper true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    ((words.drop 64).take 5 = ["וּמְבַקְּרִין", "חוֹלֵי", "יִשְׂרָאֵל", "וְחוֹלֵי", "גוֹיִם"] ∧
     (words.drop 84).take 3 = ["מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם."]) ∧
    (sharedActs.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaysOfPeaceInAMixedTown
