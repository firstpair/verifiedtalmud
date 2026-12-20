import VerifiedTalmud.Catalog
/-! 8:3:2, 8:3:3. Number the ten days from zero. The first five and the last five are complementary assignments consistent with an unspecified five. The subsequent examples also separate delivery from commencement. Leave the governing obligation open. Record the borrower’s work separately. Count the specified custodial case as supplying the owner’s presence. Compare the first coordinate when just one party is to work for the other. -/
namespace Talmud.TheTermAndTheOwnersWork
open Catalog

def paragraph2 : List String := ["הלכה:", "הַשּׁוֹאֵל", "אֶת", "הַפָּרָה", "כול׳.", "תַּנֵּי.", "הַשְׁאִילֵינִי", "פָרָתָךְ", "עֲשָׂרָה", "יָמִים", "וְהִשָּׁאֵל", "לִי", "בָהֶן", "חֲמִשָּׁה", "יָמִים.", "מֵתָה.", "מִשִּׁיעְבּוּד", "הָרִאשׁוֹנִים.", "מִשִּׁיעְבּוּד", "הָאַחֲרוֹנִים", "מֵתָה.", "הַשְׁאִילֵנִי", "פָרָתָךְ", "עֲשָׂרָה", "יָמִים", "וְהִשָּׁאֵל", "לִי", "בָהֶם", "רִאשׁוֹנִים.", "מֵתָה", "בְתוֹךְ", "הָאַחֲרוֹנִים.", "מִשִּׁעְבּוּד", "הָרִאשׁוֹנִים", "מֵתָה.", "מִשִּׁיעְבּוּד", "הָאַחֲרוֹנִים", "מֵתָה.", "הַשְׁאִילֵינִי", "פָרָתָךְ", "לָאַחַר", "עֶשֶׂר", "יָמִים.", "אָמַר", "לֵיהּ.", "סַבָּהּ", "מִן", "כְּבָר.", "מֵתָה.", "מִשִּׁיעְבּוּד", "הָרִאשׁוֹנִים", "מֵתָה.", "מִשִּׁיעְבּוּד", "הָאַחֲרוֹנִים", "מֵתָה."]
def paragraph3 : List String := ["הַשְׁאִילֵינִי", "פָרָתָךְ", "וַאֲנִי", "נִשְׁאַל", "לָךְ.", "הַשְׁאִילֵינִי", "פָרָתָךְ", "וּבוֹא", "וַעֲשֵׂה", "עִמִּי.", "הַשְׁאִילֵינִי", "קַרְדּוֹמָךְ", "וּבוֹא", "וְנַכֵּשׁ", "עִמִּי.", "הַשְׁאִילֵינִי", "תַמְחוּיָיךְ", "וּבוֹא", "וַאֲכוֹל", "עִמִּי.", "שְׁאָלָהּ", "מִן", "הַבַּיָיר", "אוֹ", "מִן", "הַסַּנְטָר", "אוֹ", "מִן", "הָאֹיקוֹמֹנוֹס", "וָמֵתָה", "כְּמִי", "שֶׁהַבְּעָלִים", "עִמּוֹ."]
def words : List String := paragraph2 ++ paragraph3

def firstFive (day : Nat) := day < 5
def laterFive (day : Nat) := 5 ≤ day ∧ day < 10
def company (ownerServes borrowerServes steward : Bool) :=
  (ownerServes || steward, borrowerServes)

theorem whichDays (d : Nat) :
    ((words.drop 8).take 7 = ["עֲשָׂרָה", "יָמִים", "וְהִשָּׁאֵל", "לִי", "בָהֶן", "חֲמִשָּׁה", "יָמִים."] ∧
     (words.drop 29).take 3 = ["מֵתָה", "בְתוֹךְ", "הָאַחֲרוֹנִים."] ∧
     (words.drop 38).take 5 = ["הַשְׁאִילֵינִי", "פָרָתָךְ", "לָאַחַר", "עֶשֶׂר", "יָמִים."]) ∧
    (d < 10 → (firstFive d ↔ ¬ laterFive d) ∧ (laterFive d ↔ ¬ firstFive d)) := by
  refine ⟨by decide, ?_⟩
  unfold firstFive laterFive
  omega

theorem directionOfWork (s : Bool) :
    ((words.drop 57).take 3 = ["וַאֲנִי", "נִשְׁאַל", "לָךְ."] ∧
     (words.drop 62).take 3 = ["וּבוֹא", "וַעֲשֵׂה", "עִמִּי."] ∧
     (words.drop 81).take 7 = ["אוֹ", "מִן", "הָאֹיקוֹמֹנוֹס", "וָמֵתָה", "כְּמִי", "שֶׁהַבְּעָלִים", "עִמּוֹ."]) ∧
    ((company false true s).1 ≠ (company true false s).1 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheTermAndTheOwnersWork
