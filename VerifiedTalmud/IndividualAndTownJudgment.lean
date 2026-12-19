import VerifiedTalmud.Catalog
/-! 10:6:1. In the mishna’s historical classification, assume the required local men from the same tribe. Use strict majority for the number led astray. This computes only the numerical threshold. Even with a majority, failure of a stated qualification returns the case to individual adjudication and its separate testimony and warning requirements. The final contrast assigns preservation of property to this individual branch. -/
namespace Talmud.IndividualAndTownJudgment
open Catalog

def words : List String := ["משנה:", "אַנְשֵׁי", "עִיר", "הַנִּדַּחַת", "אֵין", "לָהֶן", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "שֶׁנֶּאֱמַר", "יָצְאוּ", "אֲנָשִׁים", "בְּנֵי", "בְלִיַּעַל", "מִקִּרְבֶּךָ", "וַיַּדִּיחוּ", "אֶת", "יוֹשְׁבֵי", "עִירָם", "לֵאמוֹר.", "הָא", "אֵינָן", "נֶהֱרָגִין", "עַד", "שֶׁיִּהְיוּ", "מַדִּיחִים", "מֵאוֹתָהּ", "הָעִיר", "וּמֵאוֹתוֹ", "הַשֵּׁבֶט", "וְעַד", "שֶׁיּוּדַּח", "רוּבָּהּ", "וְעַד", "שֶׁיַּדִּיחוּהָ", "אֲנָשִׁים.", "הִדִּיחוּהָ", "נָשִׁים", "וּקְטַנִּים", "אוֹ", "שֶׁהוּדַּח", "מִעוּטָהּ", "אוֹ", "שֶׁהָיוּ", "מַדִּיחֶיהָ", "מֵחוּצָה", "לָהּ", "הֲרֵי", "אֵילּוּ", "כַיְּחִידִים", "צְרִיכִים", "שְׁנֵי", "עֵדִים", "וְהַתְרָיָיה", "לְכָל", "אֶחָד", "וְאֶחָד.", "זֶה", "חוֹמֶר", "בַיְחִידִים", "מִבַּמְרוּבִּים", "שֶׁהַיְחִידִים", "בִּסְקִילָה", "לְפִיכָךְ", "מָמוֹנָם", "פָּלֵט", "וְהַמְרוּבִּים", "בְּסַיִף", "לְפִיכָךְ", "מָמוֹנָן", "אָבֵד:"]

def collective (residents led : Nat) (sameCity sameTribe qualifying : Bool) :=
  sameCity = true ∧ sameTribe = true ∧ qualifying = true ∧ residents < 2 * led
def propertySaved (town : Bool) := !town

theorem textualCase (n k : Nat) :
    ((words.drop 1).take 8 = ["אַנְשֵׁי", "עִיר", "הַנִּדַּחַת", "אֵין", "לָהֶן", "חֵלֶק", "לָעוֹלָם", "הַבָּא"] ∧
     (words.drop 23).take 7 = ["עַד", "שֶׁיִּהְיוּ", "מַדִּיחִים", "מֵאוֹתָהּ", "הָעִיר", "וּמֵאוֹתוֹ", "הַשֵּׁבֶט"] ∧
     (words.drop 30).take 6 = ["וְעַד", "שֶׁיּוּדַּח", "רוּבָּהּ", "וְעַד", "שֶׁיַּדִּיחוּהָ", "אֲנָשִׁים."]) ∧
    (collective n k true true true ↔ n / 2 + 1 ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [collective]
  <;> omega

theorem consequence (n k : Nat) (c t q : Bool) :
    ((words.drop 36).take 3 = ["הִדִּיחוּהָ", "נָשִׁים", "וּקְטַנִּים"] ∧
     (words.drop 42).take 5 = ["אוֹ", "שֶׁהָיוּ", "מַדִּיחֶיהָ", "מֵחוּצָה", "לָהּ"] ∧
     (words.drop 49).take 8 = ["כַיְּחִידִים", "צְרִיכִים", "שְׁנֵי", "עֵדִים", "וְהַתְרָיָיה", "לְכָל", "אֶחָד", "וְאֶחָד."] ∧
     (words.drop 63).take 3 = ["לְפִיכָךְ", "מָמוֹנָם", "פָּלֵט"] ∧
     (words.drop 68).take 3 = ["לְפִיכָךְ", "מָמוֹנָן", "אָבֵד:"]) ∧
    (n < 2*k → ((¬ collective n k c t q ↔ c = false ∨ t = false ∨ q = false) ∧ propertySaved false = true ∧ propertySaved true = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  cases c <;> cases t <;> cases q <;> simp [collective, h, propertySaved]

end Talmud.IndividualAndTownJudgment
