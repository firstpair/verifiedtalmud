import VerifiedTalmud.Catalog
/-! 4:4:5. Measure each diner’s fill in common whole units. Treat leaving some over after both have eaten as the local criterion for this exception to the rule about a shared dish. Treat portions and spiced wine as the examples given there, and food to spare and drawing, drinking and returning as those given here. Fix agreement on the dish and vary the two descriptions of a cup independently. -/
namespace Talmud.ReturningDishAndCup
open Catalog

def words : List String := ["תַּנֵּי.", "מִן", "הַתַּמְחוּי", "הַחוֹזֵר.", "מָהוּ", "תַמְחוּי", "הַחוֹזֵר.", "תַּמָּן", "אָמְרִין.", "פִּיסְגָּתָא.", "רַבָּנִין", "דְּהָכָא", "אָמְרִין.", "תַּמֲחוּי", "שֶׁיֵּשׁ", "בּוֹ", "לֶאֱכוֹל", "וְלִשְׂבּוֹעַ", "וּלהוֹתִיר.", "תַּנֵּי.", "מִן", "הַכּוֹס", "הַחוֹזֵר.", "אֵי", "זֶהוּ", "כוֹס", "הַחוֹזֵר.", "תַּמָּן", "אָמְרִין", "קוֹנְדִּיטוֹן.", "רַבָּנִין", "דְּהָכָא", "אָמְרִין.", "מָלֵיי", "מי", "סורס", "וְקָרְחִין", "וְשָׁתְיָין", "וּמַחֲזִירִין."]
def context4s4p1 : List String := ["משנה:", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "וְנִכְנַס", "לְבַקְּרוֹ", "עוֹמֵד", "אֲבָל", "לֹא", "יוֹשֵׁב.", "וּמְרַפְּאֵהוּ", "רְפוּאַת", "נֶפֶשׁ", "אֲבָל", "לֹא", "רְפוּאַת", "מָמוֹן.", "וְרוֹחֵץ", "עִמּוֹ", "בְאַמְבָּטִי", "גְדוֹלָה", "אֲבָל", "לֹא", "בִקְטַנָּה.", "וְיָשֵׁן", "עִמּוֹ", "בַּמִּיטָּה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בִּימוֹת", "הַחַמָּה", "אֲבָל", "לֹא", "בִימוֹת", "הַגְּשָׁמִים", "מִפְּנֵי", "שֶׁהוּא", "מְהַנֵּהוּ.", "וּמֵסֵיב", "עַמּוֹ", "עַל", "הַמִּיטָּה", "וְאוֹכֵל", "עִמּוֹ", "עַל", "הַשּׁוּלְחָן", "אֲבָל", "לֹא", "מִן", "הַתַּמְחוּי.", "אֲבָל", "אוֹכֵל", "הוּא", "עִמּוֹ", "מִן", "הַתַּמְחוּי", "הַחוֹזֵר."]


def spare (food first second : Nat) := food - first - second
def there (portioned spiced : Bool) := (portioned, spiced)
def here (surplus refilledAndReturned : Bool) := (surplus, refilledAndReturned)

theorem enoughForBoth (f a b : Nat) :
    ((context4s4p1.drop 47).take 11 = ["אֲבָל", "לֹא", "מִן", "הַתַּמְחוּי.", "אֲבָל", "אוֹכֵל", "הוּא", "עִמּוֹ", "מִן", "הַתַּמְחוּי", "הַחוֹזֵר."] ∧
     (words.drop 13).take 6 = ["תַּמֲחוּי", "שֶׁיֵּשׁ", "בּוֹ", "לֶאֱכוֹל", "וְלִשְׂבּוֹעַ", "וּלהוֹתִיר."]) ∧
    ((0 < spare f a b ↔ a + b + 1 ≤ f) ∧ spare f a b = spare f b a) := by
  refine ⟨by decide, ?_⟩
  unfold spare
  omega

theorem independentExamples (p s r : Bool) :
    ((context4s4p1.drop 47).take 11 = ["אֲבָל", "לֹא", "מִן", "הַתַּמְחוּי.", "אֲבָל", "אוֹכֵל", "הוּא", "עִמּוֹ", "מִן", "הַתַּמְחוּי", "הַחוֹזֵר."] ∧
     (words.drop 7).take 3 = ["תַּמָּן", "אָמְרִין.", "פִּיסְגָּתָא."] ∧
     (words.drop 27).take 3 = ["תַּמָּן", "אָמְרִין", "קוֹנְדִּיטוֹן."] ∧
     (words.drop 33).take 6 = ["מָלֵיי", "מי", "סורס", "וְקָרְחִין", "וְשָׁתְיָין", "וּמַחֲזִירִין."]) ∧
    ((there p s).1 = (here p r).1 ∧ (there p s ≠ here p r ↔ s ≠ r)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases r <;> decide

end Talmud.ReturningDishAndCup
