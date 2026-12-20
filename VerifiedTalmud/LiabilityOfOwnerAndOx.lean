import VerifiedTalmud.Catalog
import VerifiedTalmud.ProductiveNeed
/-! 3:10:1. Use a positive flag for the stated consequence, including release in the eye and tooth example. For the last two, the passage sets aside personal civil payment in cases of capital jurisdiction. Ben Pedaia names burning among exceptions to ordinary destructive action. Apply Yoḥanan’s additional requirement of a productive need to the personal burning alone, without attributing that need to the animal. -/
namespace Talmud.LiabilityOfOwnerAndOx
open Catalog

def words : List String := ["משנה:", "יֵשׁ", "חַיָיב", "עַל", "מַעֲשֵׂה", "שׁוֹרוֹ", "וּפָטוּר", "עַל", "מַעֲשֵׂה", "עַצְמוֹ.", "פָּטוּר", "עַל", "מַעֲשֵׂה", "שׁוֹרוֹ", "וּחַיָיב", "עַל", "מַעֲשֵׂה", "עַצְמוֹ.", "שׁוֹרוֹ", "שֶׁבִּיֵישׁ", "פָּטוּר", "הוּא", "שֶׁבִּיֵישׁ", "חַיָיב.", "שׁוֹרוֹ", "שֶׁסִּימָּה", "אֶת", "עֵין", "עַבְדּוֹ", "וְהִפִּיל", "אֶת", "שִׁנּוֹ", "פָּטוּר", "וְהוּא", "שֶׁסִּימָּה", "אֶת", "עֵין", "עַבְדּוֹ", "וְהִפִּיל", "אֶת", "שִׁנּוֹ", "חַיָיב.", "שׁוֹרוֹ", "שֶׁחָבַל", "בְּאָבִיו", "וּבְאִמּוֹ", "חַיָיב", "וְהוּא", "שֶׁחָבַל", "בְּאָבִיו", "וּבְאִמּוֹ", "פָּטוּר.", "שׁוֹרוֹ", "שֶׁהִדְלִיק", "אֶת", "הַגָּדִישׁ", "בַּשַׁבָּת", "חַיָיב", "וְהוּא", "שֶׁהִדְלִיק", "אֶת", "הַגָּדִישׁ", "בַּשַׁבָּת", "פָּטוּר", "מִפְּנֵי", "שֶׁנִּידּוֹן", "בְּנַפְשׁוֹ."]
def context3s10p2 : List String := ["הלכה:", "שְׁנֵי", "שְׁוָורִין", "תַּמִּים", "כול׳.", "בֵּן", "פְּדָיָיא", "אָמַר.", "כָּל", "הַמְקַלְקְלִין", "פְּטוּרִין", "חוּץ", "מִן", "הַמַּבְעִיר", "וְהָעוֹשֶׂה", "חַבּוּרָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "בְּמַּבְעִיר", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיְּהֵא", "צָרִיךְ", "לָאֶפֶר.", "וְהָעוֹשֶׂה", "חַבּוּרָה", "אֵין", "חַיָיב", "עַד", "שֶׁיְּהֵא", "צָרִיךְ", "לַדָּם.", "וְהָתַנִּינָן.", "שׁוֹרוֹ.", "שׁוֹרוֹ", "צָרִיךְ", "אֶת", "הָאֶפֶר."]


inductive Act where
  | humiliation | emancipation | parentInjury | sabbathFire
  deriving DecidableEq
def civil (ox : Bool) (a : Act) :=
  match a with
  | .humiliation | .emancipation => !ox
  | .parentInjury | .sabbathFire => ox

def inPassage (p : Person) : Bool :=
  if p = «bar-pedaiah» then decide ((context3s10p2.drop 5).take 3 = ["בֵּן", "פְּדָיָיא", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context3s10p2.drop 16).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem twoDirections (a : Act) :
    ((words.drop 18).take 6 = ["שׁוֹרוֹ", "שֶׁבִּיֵישׁ", "פָּטוּר", "הוּא", "שֶׁבִּיֵישׁ", "חַיָיב."] ∧
     (words.drop 24).take 5 = ["שׁוֹרוֹ", "שֶׁסִּימָּה", "אֶת", "עֵין", "עַבְדּוֹ"] ∧
     (words.drop 42).take 5 = ["שׁוֹרוֹ", "שֶׁחָבַל", "בְּאָבִיו", "וּבְאִמּוֹ", "חַיָיב"] ∧
     (words.drop 52).take 6 = ["שׁוֹרוֹ", "שֶׁהִדְלִיק", "אֶת", "הַגָּדִישׁ", "בַּשַׁבָּת", "חַיָיב"]) ∧
    (civil true a ≠ civil false a ∧ (civil false a = true ↔ a = .humiliation ∨ a = .emancipation)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem needForAshes (ashes blood : Prop) :
    (inPassage «bar-pedaiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context3s10p2.drop 19).take 7 = ["בְּמַּבְעִיר", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיְּהֵא", "צָרִיךְ", "לָאֶפֶר."] ∧
     (words.drop 58).take 9 = ["וְהוּא", "שֶׁהִדְלִיק", "אֶת", "הַגָּדִישׁ", "בַּשַׁבָּת", "פָּטוּר", "מִפְּנֵי", "שֶׁנִּידּוֹן", "בְּנַפְשׁוֹ."]) ∧
    (ProductiveNeed.passes «rabbi-yochanan-b-napacha» True ashes False blood ↔ ashes) := by
  refine ⟨by decide, ?_⟩
  simp [ProductiveNeed.passes]

end Talmud.LiabilityOfOwnerAndOx
