import VerifiedTalmud.Catalog
/-! 14:1:2–3. For the money case require both components of the stated procedure, holding the other conditions fixed. The contrast excludes applying the same gesture procedure to the second form of betrothal. This concerns only the case discussed. -/
namespace Talmud.GesturesAndTheModeOfBetrothal
open Catalog

def paragraph2 : List String := ["הלכה:", "חֵרֵשׁ", "שֶׁנָּשָׂא", "פִיקַּחַת", "כול׳.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "רוֹמֵז", "וְהוּא", "נוֹתֵן", "לָהּ", "גִּיטָּהּ.", "כְּשֵׁם", "שֶׁהוּא", "רוֹמֵז", "כָּךְ", "הוּא", "נִרְמָז."]
def paragraph3 : List String := ["מַתְנִיתָא", "בְשֶׁקִּידְּשָׁהּ", "בַּכֶּסֶף.", "אֲבָל", "אִם", "קִידְּשָׁהּ", "בִּבְעִילָה", "קִידּוּשָׁיו", "מַעֲשֶׂה", "וְגֵירוּשָׁיו", "אֵינוֹ", "מַעֲשֶׂה."]

def words : List String := paragraph2 ++ paragraph3
abbrev route72 (money gesture delivery : Bool) := money && gesture && delivery

theorem textualCase (g d : Bool) :
    ((words.drop 8).take 5 = ["רוֹמֵז", "וְהוּא", "נוֹתֵן", "לָהּ", "גִּיטָּהּ."] ∧
     (words.drop 19).take 3 = ["מַתְנִיתָא", "בְשֶׁקִּידְּשָׁהּ", "בַּכֶּסֶף."]) ∧
    (route72 true g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence (g d : Bool) :
    ((words.drop 22).take 9 = ["אֲבָל", "אִם", "קִידְּשָׁהּ", "בִּבְעִילָה", "קִידּוּשָׁיו", "מַעֲשֶׂה", "וְגֵירוּשָׁיו", "אֵינוֹ", "מַעֲשֶׂה."]) ∧
    ((route72 true g d ≠ route72 false g d) ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.GesturesAndTheModeOfBetrothal
