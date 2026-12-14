import VerifiedTalmud.Catalog
/-! 3:8:1. The first flag marks a vow away from pilgrims to Jerusalem rather than Sabbath keepers; the second marks a Samaritan. Samaritans keep the Sabbath, so that vow covers them. Samaritans do not go up to Jerusalem, so that vow forbids only Jews. -/
namespace Talmud.VowFromSabbathKeepersAndPilgrims
open Catalog

def words : List String := ["משנה:", "הַנּוֹדֵר", "מִשּׁוֹבְתֵי", "שַׁבָּת", "אָסוּר", "בְּיִשְׂרָאֵל", "וְאָסוּר", "בַּכּוּתִים.", "מֵאוֹכְלֵי", "שׁוּם", "אָסוּר", "בְּיִשְׂרָאֵל", "וְאָסוּר", "בַּכּוּתִים.", "מֵעוֹלֵי", "יְרוּשָׁלַיִם", "אָסוּר", "בְּיִשְׂרָאֵל", "וּמוּתָּר", "בַּכּוּתִים.", "קוֹנָם", "שֶׁאֵינִי", "נֶהֱנֶה", "לִבְנֵי", "נֹחַ", "מוּתָּר", "בְּיִשְׂרָאֵל", "וְאָסוּר", "בְּאוּמּוֹת.", "שֶׁאֵינִי", "נֶהֱנֶה", "לִבְנֵי", "אַבְרָהָם", "אָסוּר", "בְּיִשְׂרָאֵל", "וּמוּתָּר", "בְּאוּמּוֹת.", "שֶׁאֵינִי", "נֶהֱנֶה", "לְיִשְׂרָאֵל", "לוֹקֵחַ", "בְּיֵתֶר", "וּמוֹכֵר", "בְּפָחוֹת.", "שֶׁיִּשְׂרָאֵל", "נֶהֱנִין", "לִי", "לוֹקֵחַ", "בְּפָחוֹת", "וּמוֹכֵר", "בְּיֵתֶר", "אֵין", "שׁוֹמְעִים", "לוֹ.", "שֶׁאֵינִי", "נֶהֱנֶה", "לָהֶם", "וְהֵם", "לִי", "יַהֲנֶה", "לָאוּמּוֹת."]

abbrev forbiddenWith (vowAgainstPilgrims isSamaritan : Bool) := !(vowAgainstPilgrims && isSamaritan)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 6 = ["מִשּׁוֹבְתֵי", "שַׁבָּת", "אָסוּר", "בְּיִשְׂרָאֵל", "וְאָסוּר", "בַּכּוּתִים."]) ∧
    (forbiddenWith false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 14).take 6 = ["מֵעוֹלֵי", "יְרוּשָׁלַיִם", "אָסוּר", "בְּיִשְׂרָאֵל", "וּמוּתָּר", "בַּכּוּתִים."]) ∧
    (forbiddenWith true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowFromSabbathKeepersAndPilgrims
