import VerifiedTalmud.Catalog
/-! 13:11:2. Use the cases of compulsion as stated in the discussion. Assume exactly one spouse requests the move. Both destinations give the same result with the same requesting spouse. The last case repeats the masculine pronoun in the Hebrew. Follow the aligned note in taking the wife as the person who wants to leave there. Distinguish an order to stay from the absence of an order to go. -/
namespace Talmud.MovesToTheLandAndToJerusalem
open Catalog

def words : List String := ["הלכה:", "הַכֹּל", "מַעֲלִין", "כול׳.", "הוּא", "רוֹצֶה", "לַעֲלוֹת", "לְאֶרֶץ", "יִשְׂרָאֵל", "וְהִיא", "אֵינָהּ", "רוֹצָה", "כּוֹפִין", "אוֹתָהּ", "לַעֲלוֹת.", "הִיא", "רוֹצָה", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "אֵין", "כּוֹפִין", "אוֹתוֹ", "לַעֲלוֹת.", "הוּא", "רוֹצֶה", "לַעֲלוֹת", "לִירוּשָׁלֵם", "וְהִיא", "אֵינָהּ", "רוֹצָה", "כּוֹפִין", "אוֹתָהּ", "לַעֲלוֹת.", "הִיא", "רוֹצָה", "לַעֲלוֹת", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "אֵין", "כּוֹפִין", "אוֹתוֹ", "לַעֲלוֹת.", "הוּא", "רוֹצֶה", "לָצֵאת", "לְחוּצָה", "לָאֶרֶץ", "וְהִיא", "אֵינָהּ", "רוֹצָה", "אֵין", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "הִוא", "רוֹצָה", "לָצֵאת", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "כּוֹפִין", "אוֹתָהּ", "שֶׁלֹּא", "לָצֵאת."]
def context13s11p1 : List String := ["משנה:", "הַכֹּל", "מַעֲלִין", "לְאֶרֶץ", "יִשְׂרָאֵל", "וְאֵין", "הַכֹּל", "מוֹצִיאִין.", "הַכֹּל", "מַעֲלִין", "לִירוּשָׁלֵם", "וְאֵין", "הַכֹּל", "מוֹצִיאִין.", "אֶחָד", "הָאֲנָשִׁים", "וְאֶחָד", "הַנָּשִׁים.", "כֵּיצַד", "נָשָׂא", "אִשָּׁה", "בְּאֶרֶץ", "יִשְׂרָאֵל", "וְגֵרְשָׁהּ", "בְּאֶרֶץ", "יִשְׂרָאֵל", "נוֹתֵן", "לָהּ", "מִמָּעוֹת", "אֶרֶץ", "יִשְׂרָאֵל.", "נָשָׂא", "אִשָּׁה", "בְּאֶרֶץ", "יִשְׂרָאֵל", "וְגֵרְשָׁהּ", "בְּקַפּוֹדָקִיָיה", "נוֹתֵן", "לָהּ", "מִמָּעוֹת", "אֶרֶץ", "יִשְׂרָאֵל.", "נָשָׂא", "אִשָּׁה", "בְּקַפּוֹדָקִיָיה", "וְגֵרְשָׁהּ", "בְּאֶרֶץ", "יִשְׂרָאֵל", "נוֹתֵן", "לָהּ", "מִמָּעוֹת", "אֶרֶץ", "יִשְׂרָאֵל.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מִמָּעוֹת", "קַפּוֹדָקִיָיה.", "נָשָׂא", "אִשָּׁה", "בְּקַפּוֹדָקִיָיה", "וְגֵרְשָׁהּ", "בְּקַפּוֹדָקִיָיה", "נוֹתֵן", "לָהּ", "מִמָּעוֹת", "קַפּוֹדָקִיָיה."]


inductive Direction where
  | toLand | toCity | abroad
  deriving DecidableEq
def compels (d : Direction) (husbandRequests : Bool) :=
  match d with
  | .toLand | .toCity => husbandRequests
  | .abroad => !husbandRequests
def orderedToMove (d : Direction) (husbandRequests : Bool) :=
  compels d husbandRequests && !decide (d = .abroad)

theorem twoDestinations (h : Bool) :
    ((context13s11p1.drop 8).take 6 = ["הַכֹּל", "מַעֲלִין", "לִירוּשָׁלֵם", "וְאֵין", "הַכֹּל", "מוֹצִיאִין."] ∧
     (words.drop 4).take 11 = ["הוּא", "רוֹצֶה", "לַעֲלוֹת", "לְאֶרֶץ", "יִשְׂרָאֵל", "וְהִיא", "אֵינָהּ", "רוֹצָה", "כּוֹפִין", "אוֹתָהּ", "לַעֲלוֹת."] ∧
     (words.drop 15).take 9 = ["הִיא", "רוֹצָה", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "אֵין", "כּוֹפִין", "אוֹתוֹ", "לַעֲלוֹת."] ∧
     (words.drop 24).take 10 = ["הוּא", "רוֹצֶה", "לַעֲלוֹת", "לִירוּשָׁלֵם", "וְהִיא", "אֵינָהּ", "רוֹצָה", "כּוֹפִין", "אוֹתָהּ", "לַעֲלוֹת."]) ∧
    (orderedToMove .toLand h = orderedToMove .toCity h ∧ (orderedToMove .toCity h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem abroad (h : Bool) :
    ((words.drop 44).take 12 = ["הוּא", "רוֹצֶה", "לָצֵאת", "לְחוּצָה", "לָאֶרֶץ", "וְהִיא", "אֵינָהּ", "רוֹצָה", "אֵין", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת."] ∧
     (words.drop 56).take 10 = ["הִוא", "רוֹצָה", "לָצֵאת", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "כּוֹפִין", "אוֹתָהּ", "שֶׁלֹּא", "לָצֵאת."]) ∧
    (orderedToMove .abroad h = false ∧ (compels .abroad h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MovesToTheLandAndToJerusalem
