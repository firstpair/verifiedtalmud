import VerifiedTalmud.Catalog
/-! 5:8:1. In the answer to Rabbi Akiva, measuring from the mouth along the cave, occupation adds exactly the full length of the cave to the available distance. With a fixed allowance and the entrance reached before exhaustion, the endpoint is strictly inside just when the outside approach plus cave length exceeds two thousand. -/
namespace Talmud.AkivaCaveResidence
open Catalog

def words : List String := ["משנה:", "אָמַר", "לָהֶן", "רִבִּי", "עֲקִיבָה", "אֵי", "אַתֶּם", "מוֹדִין", "לִי", "בְּנוֹתֵן", "אֶת", "עֵירוּבוֹ", "עַל", "פִּי", "הַמְּעָרָה", "שֶׁאֵין", "לוֹ", "מִמְּקוֹם", "עֵירוּבוֹ", "אֶלָּא", "אַלְפַּיִם", "אַמָּה.", "אָמְרוּ", "לוֹ", "אֵימָתַי", "בִּזְמַן", "שֶׁאֵין", "בָּהּ", "דִּיוּרִין", "אֲבָל", "בִּזְמַן", "שֶׁיֵּשׁ", "בָּהּ", "דִּיוּרִין", "מְהַלֵּךְ", "אֶת", "כּוּלָּהּ", "וְחוּצָה", "לָהּ", "אַלְפַּיִם", "אַמַּה.", "נִמְצָא", "קַל", "בְּתוֹכָהּ", "מֵעַל", "גַּבָּהּ.", "וְלַמּוֹדֵד", "שֶׁאָמְרוּ", "נוֹתְנִין", "לוֹ", "אַלְפַּיִם", "אַמָּה", "שֶׁאֲפִילוּ", "סוֹף", "מִידָּתוֹ", "כָּלֶה", "בַמְּעֳרָה:"]

def reach (occupied : Bool) (length : Nat) := if occupied then length + 2000 else 2000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 7 = ["שֶׁאֵין", "לוֹ", "מִמְּקוֹם", "עֵירוּבוֹ", "אֶלָּא", "אַלְפַּיִם", "אַמָּה."] ∧
     (words.drop 29).take 12 = ["אֲבָל", "בִּזְמַן", "שֶׁיֵּשׁ", "בָּהּ", "דִּיוּרִין", "מְהַלֵּךְ", "אֶת", "כּוּלָּהּ", "וְחוּצָה", "לָהּ", "אַלְפַּיִם", "אַמַּה."]) ∧
    (reach true n - reach false n = n) := by
  refine ⟨by decide, ?_⟩
  change (n+2000)-2000 = n
  omega

theorem consequence (walk n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 11 = ["וְלַמּוֹדֵד", "שֶׁאָמְרוּ", "נוֹתְנִין", "לוֹ", "אַלְפַּיִם", "אַמָּה", "שֶׁאֲפִילוּ", "סוֹף", "מִידָּתוֹ", "כָּלֶה", "בַמְּעֳרָה:"]) ∧
    (walk < reach false n → (reach false n - walk < n ↔ 2000 < walk+n)) := by
  refine ⟨by decide, ?_⟩
  change walk < 2000 → (2000-walk < n ↔ 2000 < walk+n)
  omega

end Talmud.AkivaCaveResidence
