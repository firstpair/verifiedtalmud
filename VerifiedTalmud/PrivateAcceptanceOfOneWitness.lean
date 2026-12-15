import VerifiedTalmud.Catalog
/-! 4:1:17–19. Hold the monetary claim and remaining oath conditions fixed. Separate personal fitness from the required witness count. Assume the testimony would establish payment in court if both qualification requirements hold. -/
namespace Talmud.PrivateAcceptanceOfOneWitness
open Catalog

def paragraph17 : List String := ["בַּכְּשֵׁרִין", "לֹא", "בִפְסוּלִין.", "מְנַיִין.", "אִם", "לֹא", "יַגִּיד", "וְנָשָׂא", "עֲווֹנוֹ.", "אֶת", "שֶׁמַּגִּיד", "וַחֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן.", "יָצָא", "פָסוּל", "שֶׁמַּגִּיד", "וְאֵין", "חֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן."]
def paragraph18 : List String := ["בִּפְנֵי", "בֵית", "דִּין.", "לְהוֹצִיא", "עֵד", "אֶחָד.", "בְּשֶׁאָמְרוּ", "לֹו.", "הֲרֵי", "אַתְּ", "מְקוּבָּל", "עָלֵינוּ", "כִּשְׁנֵי", "עֵדִים.", "יְהֵא", "חַיָיב.", "תַּלְמוּד", "לוֹמַר", "וְהוּא", "עֵד", "אוֹ", "רָאָה", "אוֹ", "יָדָע", "אִם", "לֹא", "יַגִּיד", "וְנָשָׂא", "עֲוֹנוֹ.", "אֵת", "שֶׁכָּשֵׁר", "לָהָעִיד", "עֵדוּת", "תּוֹרָה.", "יָצָא", "אֶחָד", "שֶׁאֵינוֹ", "כָּשֵׁר", "לָהָעִיד."]
def paragraph19 : List String := ["שֶׁלֹּא", "בִּפְנֵי", "בֵית", "דִּין.", "אִם", "לֹא", "יַגִּיד", "וְנָשָׂא", "עֲווֹנוֹ.", "מָקוֹם", "שֶׁמַּגִּיד", "וַחֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן.", "יָצָא", "חוּץ", "לְבֵית", "דִּין", "אֲפִילוּ", "מַגִּיד", "אֵין", "חֲבֵירוֹ", "מְשַׁלֵּם."]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev statutory (fit pair court : Bool) := fit && pair && court
abbrev privateTest (fit pair court accepted : Bool) := fit && (pair || accepted) && court

theorem textualCase (f p c a : Bool) :
    ((words.drop 29).take 6 = ["הֲרֵי", "אַתְּ", "מְקוּבָּל", "עָלֵינוּ", "כִּשְׁנֵי", "עֵדִים."] ∧
     (words.drop 50).take 5 = ["אֵת", "שֶׁכָּשֵׁר", "לָהָעִיד", "עֵדוּת", "תּוֹרָה."]) ∧
    (statutory f p c ≠ privateTest f p c a ↔ f = true ∧ p = false ∧ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> cases c <;> cases a <;> decide

theorem consequence (f p : Bool) :
    ((words.drop 69).take 5 = ["מָקוֹם", "שֶׁמַּגִּיד", "וַחֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן."] ∧
     (words.drop 74).take 9 = ["יָצָא", "חוּץ", "לְבֵית", "דִּין", "אֲפִילוּ", "מַגִּיד", "אֵין", "חֲבֵירוֹ", "מְשַׁלֵּם."]) ∧
    (statutory f p true ≠ statutory f p false ↔ f = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.PrivateAcceptanceOfOneWitness
