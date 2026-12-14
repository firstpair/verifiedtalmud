import VerifiedTalmud.Catalog
/-! 11:5:4–5. Each son may be the priest and may be the slave. A fit woman is barred because he may be unfit, and an unfit woman because he may be fit. One is offered whole and one has a handful removed and is eaten. -/
namespace Talmud.MixedSonsOfPriestess
open Catalog

def paragraph4 : List String := ["וְאֵין", "נוֹשְׂאִין", "נָשִׁים", "לֹא", "כְשֵּׁירוֹת", "וְלֹא", "פְסוּלוֹת.", "לֹא", "כְשֵׁירוֹת", "מִפְּנֵי", "הַפָּסוּל.", "וְלֹא", "פְסוּלוֹת", "מִפְּנֵי", "הַכָּשֵׁר."]
def paragraph5 : List String := ["מַהוּ", "שֶׁיָּבִיאוּ", "מִנְחָה", "אַחַת", "וּתְהֵא", "קְרֵיבָה", "בְכָלִיל.", "תַּנֵּי.", "מְבִיאִין", "מִנְחָה", "אַחַת", "וּמַתְנִין", "עָלֶיהָ", "וּתְהֵא", "קְרֵיבָה", "בְכָלִיל.", "מַהוּ", "שֶׁיָּבִיאוּ", "שְׁתֵּי", "מְנָחוֹת", "אַחַת", "קְרֵיבָה", "בְכָלִיל", "וְאַחַת", "נִקְמֶצֶת", "וְנֶאֱכֶלֶת.", "תַּנֵי.", "מְבִיאִין", "שְׁתֵּי", "מְנָחוֹת", "אַחַת", "קְרֵיבָה", "בְּכָלִיל", "וְאַחַת", "נִקְמֶצֶת", "וְנֶאֱכֶלֶת.", "מַהוּ", "שֶׁיָּעִידוּ", "עֵדוּת", "אַחַת", "וְתַעֲלֶה", "לָהֶם", "עֵדוּת", "אַחַת.", "אוֹ", "יָיבֹא", "כְהַהִיא", "דָמַר", "רִבִּי", "זְעִירָא", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב", "אַסִּי.", "מֵאַחַר", "שֶׁאִילּוּ", "יִמְצְאוּ", "הָעֵדִים", "זוֹמְמִין", "אֵין", "נֶהֱרָגִין", "וְאֵין", "הַהוֹרֵג", "נֶהֱרָג.", "אַף", "הָכָא", "כֵן."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayMarry (fitWoman doubtFit doubtUnfit : Bool) := if fitWoman then !doubtUnfit else !doubtFit

theorem textualCase (f : Bool) :
    ((words.drop 11).take 3 = ["וְלֹא", "פְסוּלוֹת", "מִפְּנֵי"]) ∧
    (mayMarry f true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (whole eaten : Nat) :
    ((words.drop 42).take 8 = ["מְבִיאִין", "שְׁתֵּי", "מְנָחוֹת", "אַחַת", "קְרֵיבָה", "בְּכָלִיל", "וְאַחַת", "נִקְמֶצֶת"]) ∧
    (whole = 1 → eaten = 1 → whole + eaten = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MixedSonsOfPriestess
