import VerifiedTalmud.Catalog
/-! 1:8:1–3. Count the donkey or litter, the staffs and the food as one each. The second flag marks going to testify. Going out to announce that the month was fixed does not qualify. -/
namespace Talmud.SabbathForNewMoonWitnesses
open Catalog

def paragraph1 : List String := ["משנה:", "מִי", "שֶׁרָאָה", "אֶת", "הַחֹדֶשׁ", "וְאֵינוֹ", "יָכוֹל", "לְהַלֵּךְ", "מוֹלִיכִין", "אוֹתוֹ", "עַל", "הַחֲמוֹר", "אֲפִילּוּ", "בַמִּיטָּה.", "אִם", "צוֹדֶה", "לָהֶן", "לוֹקְחִין", "בְּיָדָן", "מַקְּלוֹת.", "וְאִם", "הָ‍יְתָה", "דֶרֶךְ", "רְחוֹקָה", "לוֹקְחִין", "בְּיָדָן", "מְזוֹנוֹת", "שֶׁעַל", "מַהֲלַךְ", "לַיְלָה", "וָיוֹם", "מְחַלְּלִין", "אֶת", "הַשַּׁבָּת", "וְיוֹצְאִין", "לְעֵדוּת", "הַחֹדֶשׁ.", "שֶׁנֶּאֱמַר", "אֵלֶּה", "מוֹעֲדֵי", "ה׳", "מִקְרָאֵי", "קוֹדֶשׁ."]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יִצְחָק.", "דִּיבְּרָה", "הַתּוֹרָה", "בְּכָל", "לָשׁוֹן.", "הָאִישׁ", "מִשְׁתָּאֵה", "לָהּ.", "כָּל", "גָּרָב", "שֶׁהוּא", "מַחֲזִיק", "סָאתַיִם.", "אִם", "צוֹדֶה", "לָהֶם", "לוֹקְחִים", "בְּיָדָן", "מַקְּלוֹת."]
def paragraph3 : List String := ["יָכוֹל", "כְּשֵׁם", "שֶׁמְחַלְּלִין", "אֶת", "הַשַּׁבָּת", "לְהָעִיד", "עֲלֵיהֶן", "כָּךְ", "מְחַלְּלִין", "אֶת", "הַשַּׁבָּת", "עֲלֵיהֶן", "לְהוֹדִיעַ", "שֶׁנִּתְקַיְימוּ.", "תַּלְמוּד", "לוֹמַר", "אֲשֶׁר", "תִּקְרְאוּ.", "עַל", "קְרִיאָתָן", "אַתְּ", "מְחַלֵּל", "אֶת", "הַשַּׁבָּת.", "אֵין", "אַתְּ", "מְחַלֵּל", "הַשַּׁבָּת", "לְהוֹדִיעַ", "שֶׁנִּתְקַיְימוּ."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sabbathSetAside (forNewMoon toTestify : Bool) := forNewMoon && toTestify

theorem textualCase (ride staffs food : Nat) :
    ((words.drop 24).take 3 = ["לוֹקְחִין", "בְּיָדָן", "מְזוֹנוֹת"]) ∧
    (ride = 1 → staffs = 1 → food = 1 → ride + staffs + food = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    ((words.drop 89).take 5 = ["אֵין", "אַתְּ", "מְחַלֵּל", "הַשַּׁבָּת", "לְהוֹדִיעַ"]) ∧
    (sabbathSetAside true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SabbathForNewMoonWitnesses
