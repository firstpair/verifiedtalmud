import VerifiedTalmud.Catalog
/-! 4:1:2. Encode only the textual contrasts as idealized patterns for the two ritual categories. The predicates do not evaluate actual symptoms. A mixed pattern in this two-description model remains unresolved. The Mishnah separately withholds two consequences in its case of doubt. No identification of the precise cause of that doubt is assumed. -/
namespace Talmud.TwoDescriptionsAndTheConsequenceOfDoubt
open Catalog

def words : List String := ["הלכה:", "בְּנוֹת", "כּוּתִים", "נִידּוֹת", "מֵעֲרִיסָתָן", "כול׳.", "דַּם", "נִידָּה", "זָהוּם", "דַּם", "בְּתוּלִים", "אֵינוֹ", "זָהוּם.", "דַּם", "נִידָּה", "אָדוֹם", "דַּם", "בְּתוּלִים", "אֵינוֹ", "אָדוֹם.", "דַּם", "נִידָּה", "מִן", "הַמָּקוֹר", "דַּם", "בְּתוּלִים", "אֵינוֹ", "מִן", "הַמָּקוֹר", "אֶלָּא", "מִן", "הַצַּד."]
def context4s1p1 : List String := ["משנה:", "בְּנוֹת", "כּוּתִים", "נִידּוֹת", "מֵעֲרִיסָתָן.", "וְהַכּוּתִּים", "מְטַמְּאִין", "מִשְׁכָּב", "תַּחְתּוֹן", "כָּעֶלְיוֹן", "מִפְּנֵי", "שֶׁהֵן", "בּוֹעֲלֵי", "נִידּוֹת", "וְהֵן", "יוֹשְׁבוֹת", "עַל", "כָּל", "דָּם.", "וְאֵין", "חַיָיבִין", "עֲלֵיהֶן", "עַל", "בִּיאַת", "הַמִּקְדָּשׁ", "וְאֵין", "שׂוֹרְפִין", "עֲלֵיהֶן", "אֶת", "הַתְּרוּמָה", "מִפְּנֵי", "שֶׁטוּמְאָתָן", "בְּסָפֵק."]


def agrees (menstrual soiled red fromSource : Bool) :=
  decide (soiled = menstrual ∧ red = menstrual ∧ fromSource = menstrual)
def certain (a b c : Bool) := agrees true a b c || agrees false a b c

theorem threeContrasts (a b c : Bool) :
    ((words.drop 6).take 7 = ["דַּם", "נִידָּה", "זָהוּם", "דַּם", "בְּתוּלִים", "אֵינוֹ", "זָהוּם."] ∧
     (words.drop 13).take 7 = ["דַּם", "נִידָּה", "אָדוֹם", "דַּם", "בְּתוּלִים", "אֵינוֹ", "אָדוֹם."] ∧
     (words.drop 20).take 12 = ["דַּם", "נִידָּה", "מִן", "הַמָּקוֹר", "דַּם", "בְּתוּלִים", "אֵינוֹ", "מִן", "הַמָּקוֹר", "אֶלָּא", "מִן", "הַצַּד."]) ∧
    (¬ (agrees true a b c = true ∧ agrees false a b c = true) ∧ (certain a b c = true ↔ a = b ∧ b = c)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem unresolvedPattern (a b : Bool) :
    ((context4s1p1.drop 19).take 14 = ["וְאֵין", "חַיָיבִין", "עֲלֵיהֶן", "עַל", "בִּיאַת", "הַמִּקְדָּשׁ", "וְאֵין", "שׂוֹרְפִין", "עֲלֵיהֶן", "אֶת", "הַתְּרוּמָה", "מִפְּנֵי", "שֶׁטוּמְאָתָן", "בְּסָפֵק."] ∧
     (words.drop 13).take 7 = ["דַּם", "נִידָּה", "אָדוֹם", "דַּם", "בְּתוּלִים", "אֵינוֹ", "אָדוֹם."]) ∧
    (certain a b (!a) = false ∧ certain a b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDescriptionsAndTheConsequenceOfDoubt
