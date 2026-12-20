import VerifiedTalmud.Catalog
import VerifiedTalmud.WidowOfTheHighPriest
/-! 9:3:1. Use the marriage here in the sense identified by the preceding discussion. Reuse the widow test for both possible priestly ranks of the brother. The contrast is visible only for an ordinary priest. The following discussion invokes Yonah and adds cases forbidden to both. Restrict the residual permission to cases outside the expanded exclusions. Compare with applying it to every unlisted case. -/
namespace Talmud.TheNextListOfForbiddenMatches
open Catalog

def words : List String := ["משנה:", "אֲסוּרוֹת", "לָאֵילּוּ", "וְלָאֵילוּ.", "כֹּהֵן", "גָּדוֹל", "שֶׁנָּשָׂא", "אֶת", "הָאַלְמָנָה", "וְיֵשׁ", "לוֹ", "אָח", "כֹּהֵן", "גָּדוֹל", "אוֹ", "כֹהֵן", "הַדְיוֹט.", "כָּשֵׁר", "שֶׁנָּשָׂא", "חֲלָלָה", "וְיֵשׁ", "לוֹ", "אָח", "כָּשֵּׁר.", "יִשְׂרָאֵל", "שֶׁנָּשָׂא", "מַמְזֶרֶת", "וְיֵשׁ", "לוֹ", "אַח", "יִשְׂרָאֵל.", "מַמְזֵר", "שֶׁנָּשָׂא", "בַת", "יִשְׂרָאֵל", "וְיֵשׁ", "לוֹ", "אָח", "מַמְזֵר", "אֲסוּרוֹת", "לָאֵילּוּ", "וְלָאֵילוּ.", "וּשְׁאָר", "כָּל", "הַנָּשִׁים", "מוּתָּרוֹת", "לְבַעֲלֵיהֶן", "וּלְיִבְמֵיהֶן."]
def context9s3p2 : List String := ["הלכה:", "וְאִילֵּין", "אִינּוּן.", "הָא", "אִית", "לָךְ", "חוֹרָנִיין.", "סוֹטָה", "אֲסוּרָה", "לָזֶה", "וְלָזֶה.", "חֲלוּצָה", "אֲסוּרָה", "לָזֶה", "וְלָזֶה.", "פְּצוּעַ", "דַּכָּא", "שֶׁנָּשָׂא", "כְשֵּׁירָה", "וְיֵשׁ", "לוֹ", "אָח", "פְּצוּעַ", "דַּכָּא", "אַף", "אֲסוּרָה", "לָזֶה", "וְלָזֶה.", "הָדָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹנָה.", "דְּאָמַר.", "לֵית", "כְּלָלוֹי", "דְּרִבִּי", "כְלָלִין."]
def context9s2p2 : List String := ["הלכה:", "אֵילּוּ", "מוּתָּרוֹת", "לְבַעֲלֵיהֶן", "כול׳.", "לֹא", "אָמַר", "אֶלָּא", "קִידֵּשׁ.", "הָא", "אִם", "בָּעַל", "נִפְסְלָה", "בִבְעִילָה.", "הָדָא", "דְתַנִּינָן.", "אֲסוּרוֹת", "אֵילּוּ", "לָאֵילּוּ."]


def other (extra : Bool) := if extra then (false,false) else (true,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((context9s3p2.drop 29).take 3 = ["מְסַיְיעָא", "לְרִבִּי", "יוֹנָה."]) else
  false

theorem adjacentCases (p : Bool) :
    ((context9s2p2.drop 9).take 5 = ["הָא", "אִם", "בָּעַל", "נִפְסְלָה", "בִבְעִילָה."] ∧
     (words.drop 4).take 13 = ["כֹּהֵן", "גָּדוֹל", "שֶׁנָּשָׂא", "אֶת", "הָאַלְמָנָה", "וְיֵשׁ", "לוֹ", "אָח", "כֹּהֵן", "גָּדוֹל", "אוֹ", "כֹהֵן", "הַדְיוֹט."]) ∧
    (WidowOfTheHighPriest.widow p true = (false,false) ∧ (WidowOfTheHighPriest.widow p false = (false,true) ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem residualClause (e : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (context9s3p2.drop 7).take 4 = ["סוֹטָה", "אֲסוּרָה", "לָזֶה", "וְלָזֶה."] ∧
     (words.drop 1).take 3 = ["אֲסוּרוֹת", "לָאֵילּוּ", "וְלָאֵילוּ."] ∧
     (words.drop 42).take 6 = ["וּשְׁאָר", "כָּל", "הַנָּשִׁים", "מוּתָּרוֹת", "לְבַעֲלֵיהֶן", "וּלְיִבְמֵיהֶן."]) ∧
    (other e ≠ (true,true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheNextListOfForbiddenMatches
