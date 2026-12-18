import VerifiedTalmud.Catalog
/-! 7:2:1–2. The flag says whether it is what remains at the rim. About mixing the cup. -/
namespace Talmud.RimOfTheCup
open Catalog

def paragraph1 : List String := ["משנה:", "מָזְגוּ", "לוֹ", "אֶת", "הַכּוֹס", "אוֹמֵר", "מַה", "שֶׁאֲנִי", "עָתִיד", "לְשַׁיֵיר", "בְּשׁוּלֵי", "הַכּוֹס", "הֲרֵי", "הוּא", "מַעֲשֵׂר", "וּשְׁאָר", "מַעְשֵׂר", "סָמוּךְ", "לוֹ.", "זֶה", "שֶׁעָשִׂיתִי", "מַעֲשֵׂר", "עָשׂוּי", "תְּרוּמַת", "מַעֲשֵׂר", "עָלָיו", "וּמַעֲשֵׂר", "שֵׁנִי", "בְּפִיו", "וּמְחוּלָּל", "עַל", "הַמָּעוֹת."]
def paragraph2 : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתָא", "לְעִנְיָין", "מְזִיגַת", "הַכּוֹס."]

def words : List String := paragraph1 ++ paragraph2
abbrev designated3386 (rim : Bool) : Bool := rim

theorem textualCase  :
    ((words.drop 6).take 9 = ["מַה", "שֶׁאֲנִי", "עָתִיד", "לְשַׁיֵיר", "בְּשׁוּלֵי", "הַכּוֹס", "הֲרֵי", "הוּא", "מַעֲשֵׂר"]) ∧
    (designated3386 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["הלכה:", "כֵּינִי", "מַתְנִיתָא", "לְעִנְיָין", "מְזִיגַת", "הַכּוֹס."]) ∧
    (designated3386 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RimOfTheCup
