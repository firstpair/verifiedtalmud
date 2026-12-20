import VerifiedTalmud.Catalog
import VerifiedTalmud.RebuiltFloors
/-! 10:3:2. Use a single class of work with a fixed number of units. Compare two proposed valuations and take the construction-time rate as the controlling one. Transfer the negative answer for the side to the ceiling. Separately, apply Judah’s occupancy interval in the preceding case. Reimbursement closes the interval even when the roof is finished. The present question reverses who wishes to build. -/
namespace Talmud.RebuildingAtActualCost
open Catalog

def words : List String := ["הלכה:", "הַבַּיִת", "וְהָעֲלִיָיה", "כול׳.", "אֶלָּא", "בַעַל", "הַבַּיִת", "מְבַקֵּשׁ", "לִבְנוֹת", "וּבַעַל", "הָעֲלִיָיה", "אֵינוֹ", "רוֹצֶה.", "מָהוּ", "שֶׁיֹּאמַר", "לוֹ.", "גּוֹפְיָנוֹ.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "הָיְתָה", "חוֹרְבָתוֹ", "סְמוּכָה", "לְחוֹרְבַת", "חֲבֵירוֹ.", "עָמַד", "הַלָּהּ", "וּבְנָאָהּ", "בְּלֹא", "רְשׁוּתוֹ", "הֲרֵי", "זֶה", "מְחַשֵּׁב", "יְצִיאוֹתָיו", "כְּשַׁעַר", "שֶׁבָּנָה", "וְיִתֵּן", "לוֹ", "אֶת", "כָּל", "יְצִיאוֹתָיו.", "הָדָא", "אָמְרָה.", "שֶׁאֵינוֹ", "אוֹמֵר", "לוֹ.", "גּוֹפְיָנוֹ", "מִן", "הַצַּד.", "כְּשֵׁם", "שֶׁאֵינוֹ", "אוֹמֵר", "לוֹ.", "גּוֹפְיָנוֹ", "מִן", "הַצַּד.", "כָּךְ", "אֵין", "אוֹמֵר", "לוֹ.", "גּוֹפְיָנוֹ", "מִלְּמַעֲלָן."]
def context10s3p1 : List String := ["משנה:", "הַבַּיִת", "וְהָעֲלִיָיה", "שֶׁל", "שְׁנַיִם", "שֶׁנָּפְלוּ", "אָמַר", "בַּעַל", "הָעֲלִיָיה", "לְבַעַל", "הַבַּיִת", "לִבְנוֹת", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "לִבְנוֹת", "הֲרֵי", "בַּעַל", "הָעֲלִיָיה", "בוֹנֶה", "אֶת", "הַבַּיִת", "וְדָר", "בְּתוֹכוֹ", "עַד", "שֶׁיִּתֵּן", "לוֹ", "יְצִיאוֹתָיו.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "זֶה", "דָּר", "בְּתוֹךְ", "שֶׁל", "חֲבֵירוֹ", "צָרִיךְ", "לְהַעֲלוֹת", "לוֹ", "שָׂכָר", "אָלָּא", "בַּעַל", "(הַבַּיִת)", "בוֹנֶה", "אֶת", "הַבַּיִת", "וְאֶת", "הָעֲלִיָיה", "וּמְקָרֶה", "אֶת", "הָעֲלִיָיה", "וְיוֹשֵׁב", "בַּבַּיִת", "עַד", "שֶׁיִּתֵּן", "לוֹ", "אֶת", "יְצִיאוֹתָיו."]


def expenses (quantity constructionRate : Nat) := quantity * constructionRate
def mayInsist (side : Bool) := (side, side)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context10s3p1.drop 28).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem actualRate (n a b : Nat) :
    ((words.drop 24).take 5 = ["עָמַד", "הַלָּהּ", "וּבְנָאָהּ", "בְּלֹא", "רְשׁוּתוֹ"] ∧
     (words.drop 31).take 9 = ["מְחַשֵּׁב", "יְצִיאוֹתָיו", "כְּשַׁעַר", "שֶׁבָּנָה", "וְיִתֵּן", "לוֹ", "אֶת", "כָּל", "יְצִיאוֹתָיו."]) ∧
    (0 < n → (expenses n a = expenses n b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Nat.mul_right_inj (Nat.ne_of_gt h)

theorem sideAndAbove (g r p t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context10s3p1.drop 24).take 4 = ["עַד", "שֶׁיִּתֵּן", "לוֹ", "יְצִיאוֹתָיו."] ∧
     (words.drop 42).take 6 = ["שֶׁאֵינוֹ", "אוֹמֵר", "לוֹ.", "גּוֹפְיָנוֹ", "מִן", "הַצַּד."] ∧
     (words.drop 55).take 6 = ["כָּךְ", "אֵין", "אוֹמֵר", "לוֹ.", "גּוֹפְיָנוֹ", "מִלְּמַעֲלָן."]) ∧
    (mayInsist false = (false,false) ∧ (p ≤ t → ¬ RebuiltFloors.interval «rabbi-yehudah-b-ilai» g r p t)) := by
  refine ⟨by decide, ?_⟩
  simp [mayInsist, RebuiltFloors.interval] <;> omega

end Talmud.RebuildingAtActualCost
