import VerifiedTalmud.Catalog
/-! 3:3:1–2. Of the five immersions four remain in the named location. The ten sanctifications are a separate count twice the immersion total. Compare the narrow reading with the extension to every entry, even for a person already pure. The difference arises for entry without service and without immersion. -/
namespace Talmud.ImmersionEvenWithoutService
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "אָדָם", "נִכְנָס", "לָעֲזָרָה", "לָעֲבוֹדָה", "אֲפִילּוּ", "טָהוֹר", "עַד", "שֶׁיִּטְבּוֹל.", "חָמֵשׁ", "טְבִילוֹת", "וַעֲשָׂרָה", "קִדּוּשִׁין", "טוֹבֵל", "כֹּהֵן", "גָּדוֹל", "וּמְקַדֵּשׁ", "בּוֹ", "בַיּוֹם", "וְכֻלָּם", "בַּקּוֹדֶשׁ", "בֵּית", "הַפַּרְוָה", "חוּץ", "מִזּוֹ", "בִלְבָד:"]
def paragraph2 : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתַה.", "לֹא", "הָיָה", "אָדָם", "נִכְנָס", "לָעֲזָרָה", "וְלָעֲבוֹדָה", "[אֲפִילּוּ", "טָהוֹר]", "עַד", "שֶׁהוּא", "טוֹבֵל.", "לֹא", "סוֹף", "דָּבָר", "לַעֲבוֹדָה", "אֶלָּא", "אֲפִילוּ", "שֶׁלֹּא", "לַעֲבוֹדָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev sufficient448 (expanded service immersed : Bool) := immersed || !(expanded || service)

theorem textualCase  :
    ((words.drop 10).take 4 = ["חָמֵשׁ", "טְבִילוֹת", "וַעֲשָׂרָה", "קִדּוּשִׁין"] ∧
     (words.drop 24).take 3 = ["חוּץ", "מִזּוֹ", "בִלְבָד:"]) ∧
    (5-1 = 4 ∧ 10 = 2*5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s i : Bool) :
    ((words.drop 41).take 8 = ["לֹא", "סוֹף", "דָּבָר", "לַעֲבוֹדָה", "אֶלָּא", "אֲפִילוּ", "שֶׁלֹּא", "לַעֲבוֹדָה."]) ∧
    (sufficient448 false s i ≠ sufficient448 true s i ↔ s = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.ImmersionEvenWithoutService
