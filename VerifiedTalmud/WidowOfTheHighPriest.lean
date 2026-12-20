import VerifiedTalmud.Catalog
/-! 9:2:1, 9:2:2. Count four clauses, then any positive number of additional distinct examples as in the argument associated with Yonah. This tests exhaustiveness of the list alone. Record permission to the original husband and then to his brother. Use the express distinction about betrothal and the disqualifying event even though the abbreviated heading says “permitted to their husbands”. -/
namespace Talmud.WidowOfTheHighPriest
open Catalog

def paragraph1 : List String := ["משנה:", "אֵילּוּ", "מוּתָּרוֹת", "לְיִבְּמֵיהֶן", "וַאֲסוּרוֹת", "לְבַעֲלֵיהֶן", "כֹּהֵן", "גָּדוֹל", "שֶׁקִּידֵּשׁ", "אֶת", "הָאַלְמָנָה", "וְיֵשׁ", "לוֹ", "אָח", "כֹּהֵן", "הֶדְיוֹט.", "כָּשֵׁר", "שֶׁנָּשָׂא", "חֲלָלָה", "וְיֵשׁ", "לוֹ", "אָח", "חָלָל.", "יִשְׂרָאֵל", "שֶׁנָּשָׂא", "מַמְזֶרֶת", "וְיֵשׁ", "לוֹ", "אַח", "מַמְזֵר.", "מַמְזֵר", "שֶׁנָּשָׂא", "בַת", "יִשְׂרָאֵל", "וְיֵשׁ", "לוֹ", "אָח", "יִשְׂרָאֵל", "מוּתָּרוֹת", "לְיִבְּמֵיהֶן", "וַאֲסוּרוֹת", "לְבַעֲלֵיהֶן."]
def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "מוּתָּרוֹת", "לְבַעֲלֵיהֶן", "כול׳.", "לֹא", "אָמַר", "אֶלָּא", "קִידֵּשׁ.", "הָא", "אִם", "בָּעַל", "נִפְסְלָה", "בִבְעִילָה.", "הָדָא", "דְתַנִּינָן.", "אֲסוּרוֹת", "אֵילּוּ", "לָאֵילּוּ."]
def context9s2p3 : List String := ["וְאִילֵּין", "אִינּוּן.", "הָא", "אִית", "לָךְ", "חוֹרָנִיין.", "הַמַּחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ", "מִשֶּׁנִּישֵּׂאת", "אֲסוּרָה", "לַבַּעַל", "וּמוּתֶּרֶת", "לְיָבָם.", "הוּא", "שֶׁבָּא", "עַל", "אֲחוֹת", "חֲלוּצָתוֹ", "אֲסוּרָה", "לְבַעַל", "וּמוּתֶּרֶת", "לְיָבָם.", "פְּצוּעַ", "דַּכָּא", "שֶׁנָּשָׂא", "כְשֵׁירָה", "וְיֵשׁ", "לוֹ", "אָח", "כָּשֵׁר", "אֲסוּרָה", "לְבַעַל", "וּמוּתֶּרֶת", "לְיָבָם.", "הָדָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹנָה.", "דְּרִבִּי", "יוֹנָה", "אָמַר.", "לֵית", "כְּלָלוֹי", "דְּרִבִּי", "כְלָלִין."]
def words : List String := paragraph1 ++ paragraph2

def widow (ordinary consummated : Bool) := (false, ordinary && !consummated)
def listed (n : Nat) := 4 + n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((context9s2p3.drop 36).take 3 = ["מְסַיְיעָא", "לְרִבִּי", "יוֹנָה."]) else
  false

theorem fourExamples (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (context9s2p3.drop 2).take 4 = ["הָא", "אִית", "לָךְ", "חוֹרָנִיין."] ∧
     (words.drop 1).take 5 = ["אֵילּוּ", "מוּתָּרוֹת", "לְיִבְּמֵיהֶן", "וַאֲסוּרוֹת", "לְבַעֲלֵיהֶן"] ∧
     (words.drop 6).take 10 = ["כֹּהֵן", "גָּדוֹל", "שֶׁקִּידֵּשׁ", "אֶת", "הָאַלְמָנָה", "וְיֵשׁ", "לוֹ", "אָח", "כֹּהֵן", "הֶדְיוֹט."] ∧
     (words.drop 30).take 12 = ["מַמְזֵר", "שֶׁנָּשָׂא", "בַת", "יִשְׂרָאֵל", "וְיֵשׁ", "לוֹ", "אָח", "יִשְׂרָאֵל", "מוּתָּרוֹת", "לְיִבְּמֵיהֶן", "וַאֲסוּרוֹת", "לְבַעֲלֵיהֶן."]) ∧
    (0 < n → 4 < listed n ∧ listed n - 4 = n) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

theorem betrothalSpecifically (p : Bool) :
    ((words.drop 47).take 9 = ["לֹא", "אָמַר", "אֶלָּא", "קִידֵּשׁ.", "הָא", "אִם", "בָּעַל", "נִפְסְלָה", "בִבְעִילָה."] ∧
     (words.drop 58).take 3 = ["אֲסוּרוֹת", "אֵילּוּ", "לָאֵילּוּ."]) ∧
    (widow p false ≠ widow p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WidowOfTheHighPriest
