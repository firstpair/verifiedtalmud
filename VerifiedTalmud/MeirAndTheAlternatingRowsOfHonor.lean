import VerifiedTalmud.Catalog
/-! 3:3:15. For a row comprising complete pairs, one standing per pair produces a strictly smaller count than everyone standing just when the row is nonempty. On a fixed even row the move from everyone standing to alternating would reduce the count by precisely the number still standing. This compares the gestures, without equating rank to a number. -/
namespace Talmud.MeirAndTheAlternatingRowsOfHonor
open Catalog

def words : List String := ["כְּשֶׁהַנָּשִׂיא", "נִכְנָס", "כָּל", "הָעָם", "עוֹמְדִין", "מִפָּנָיו", "וְאֵין", "רְשׁוּת", "לְאֶחָד", "מֵהֶן", "לֵישֵׁב", "עַד", "שֶׁיֹּאמַר", "לָהֶם", "שְׁבוּ.", "אַב", "בֵּית", "דִּין", "שֶׁנִּכְנָס", "עוֹשִׂין", "לוֹ", "שׁוּרוֹת.", "רָצָה", "נִכְנָס", "בְּזוֹ", "רָצָה", "נִכְנָס", "בְּזוֹ.", "חָכָם", "שֶׁנִּכְנָס", "אֶחָד", "עוֹמֵד", "וְאֶחָד", "יוֹשֵׁב", "אֶחָד", "עוֹמֵד", "וְאֶחָד", "יוֹשֵׁב", "עַד", "שֶׁמַּגִּיעַ", "וְיוֹשֵׁב", "לוֹ", "בִמְקוֹמוֹ.", "רִבִּי", "מֵאִיר", "הֲוָה", "יְלִיף", "סְלַק", "לְבֵית", "וַועֲדָא", "וַהֲווֹן", "כָּל", "עַמָּא", "חָמְיָין", "לֵיהּ", "וְקַיְימוֹן", "לֵיהּ", "מִן", "קוֹמוֹי.", "כַּד", "שָׁמְעוּן", "הָהֵן", "תַּנָּיָיא", "תַנֵּי", "בָּעוֹן", "לְמֵיעֲבַד", "לֵיהּ", "כֵּן.", "כָּעַס", "וּנְפַק", "לֵיהּ.", "אָמַר", "לוֹן", "שָׁמַעְתִּי", "שֶׁמַּעֲלִין", "בַּקּוֹדֶשׁ", "וְלֹא", "מוֹרִידִין."]

def standing (pairs : Nat) := pairs
def allStand (pairs : Nat) := 2*pairs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 43).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["כָּל", "הָעָם", "עוֹמְדִין", "מִפָּנָיו"] ∧
     (words.drop 30).take 8 = ["אֶחָד", "עוֹמֵד", "וְאֶחָד", "יוֹשֵׁב", "אֶחָד", "עוֹמֵד", "וְאֶחָד", "יוֹשֵׁב"]) ∧
    (standing n < allStand n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold standing allStand
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 43).take 4 = ["רִבִּי", "מֵאִיר", "הֲוָה", "יְלִיף"] ∧
     (words.drop 74).take 4 = ["שֶׁמַּעֲלִין", "בַּקּוֹדֶשׁ", "וְלֹא", "מוֹרִידִין."]) ∧
    (allStand n - standing n = standing n) := by
  refine ⟨by decide, ?_⟩
  unfold allStand standing
  omega

end Talmud.MeirAndTheAlternatingRowsOfHonor
