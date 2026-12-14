import VerifiedTalmud.Catalog
/-! 6:5:1–2. Height in cubits; the flags mark a public road and a river that the fire crossed. The first two flags mark the words “stack” and “standing grain”; the third marks something attached to the ground. -/
namespace Talmud.FireThatCrossedAFence
open Catalog

def paragraph1 : List String := ["משנה:", "הַשּׁוֹלֵחַ", "אֶת", "הַבְּעֵירָה", "וְאָכְלָה", "עֵצִים", "אוֹ", "אֲבָנִים", "אוֹ", "עָפָר", "חַיָיב", "שֶׁנֶּאֱמַר", "כִּי", "תֵצֵא", "אֵשׁ", "וּמָצְאָה", "קוֹצִים", "וגו׳.", "עָבְרָה", "גָדֵר", "שֶׁהוּא", "גָבוֹהַּ", "אַרְבַּע", "אַמּוֹת", "אוֹ", "דֶרֶךְ", "הָרַבִּים", "אוֹ", "נָהָר", "פָּטוּר."]
def paragraph2 : List String := ["הלכה:", "הַשּׁוֹלֵחַ", "אֶת", "הַבְּעֵירָה", "וְאָכְלָה", "עֵצִים", "כול׳.", "מַה", "קוֹצִים", "מְיוּחָדִין", "שֶׁדַּרְכָּן", "לִידָּלֵק", "אַף", "אֵין", "לִי", "אֶלָּא", "דְבָרִים", "שֶׁדַּרְכָּן", "לִידָּלֵק.", "תַּלְמוּד", "לוֹמַר", "גָּדִישׁ.", "אוֹ", "מַה", "גָּדישׁ", "מְיוּחָד", "שֶׁתָּלוּשׁ", "מִן", "הַקַּרְקַע", "אַף", "אֵין", "לִי", "אֶלָּא", "דָבָר", "שֶׁתָּלוּשׁ", "מִן", "הַקַּרְקַע.", "תַּלְמוּד", "לוֹמַר", "קָמָה.", "אוֹ", "מַה", "אֵילּוּ", "וָאֵילּוּ", "מְיוּחָדִין", "שֶׁדַּרְכָּן", "לִידָּלֵק", "אַף", "אֵין", "לִי", "אֶלָּא", "דָבָר", "שֶׁדַּרְכּוֹ", "לִידָּלֵק.", "לִיחֲכָה", "נִירוֹ", "סִיפְסְפָה", "אֲבָנָיו", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "אוֹ", "הַשָּׂדֶה.", "וְיֹאמַר", "קוֹצִים", "קָמָה", "גָּדִישׁ", "וְאַל", "יֹאמַר", "שָׂדֶה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָן", "נִיחָא.", "דְּאָמַר", "מְשַׁלֵּם", "כָּל", "מַה", "שֶׁבְּתוֹכוֹ.", "וְעַל", "דַּעְתִּין", "דְּרַבָּנִין", "דְּאָמְרֵי.", "אֵינוֹ", "מְשַׁלֵּם", "אֶלָּא", "גָדִישׁ", "חִטִּים", "וְגָדִישׁ", "שְׂעוּרִים.", "לְאֵי", "זֶה", "דָבָר", "נֶאֱמַר", "שָׂדֶה", "וּלְאֵי", "זֶה", "דָבָר", "נֶאֱמַר", "גָּדִישׁ."]

def words : List String := paragraph1 ++ paragraph2
abbrev liableFire (fenceHeight : Nat) (road river : Bool) : Bool := decide (fenceHeight < 4) && !road && !river
abbrev covered (stackWord standingWord attached : Bool) : Bool := stackWord && (standingWord || !attached)

theorem textualCase  :
    ((words.drop 18).take 6 = ["עָבְרָה", "גָדֵר", "שֶׁהוּא", "גָבוֹהַּ", "אַרְבַּע", "אַמּוֹת"]) ∧
    (liableFire 3 false false = true ∧ liableFire 4 false false = false ∧ liableFire 0 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 50).take 3 = ["לוֹמַר", "גָּדִישׁ.", "אוֹ"]) ∧
    (covered true true a = true ∧ (covered true false a = true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FireThatCrossedAFence
