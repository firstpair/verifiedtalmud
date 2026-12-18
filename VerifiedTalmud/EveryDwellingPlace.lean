import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EveryDwellingPlace
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:12:7.
MODELING: Test the reply to the second-tithe objection and Lakish’s nonredeemable dough question. Available means currently edible everywhere. Redeemable includes usability in all places after redemption. -/

def literalTest (available : Prop) (qualifies : Prop) := qualifies → available

def expanded (p : Person) (available : Prop) (redeemable : Prop) (qualifies : Prop) := p=«rabbi-shimon-b-lakish» ∧ (qualifies → available ∨ redeemable)

def attribution7 : List String := ["מְנַיִין", "שֶׁהַכֹּהֲנִים", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בַּחַלָּה", "וּבַתְּרוּמָה", "וְיִשְׂרָאֵל", "בְּמַעֲשֵׂר", "שֵׂינִי", "בַפֶּסַח.", "תַּלְמוּד", "לֹומַר", "תֹּאכְלוּ", "מַצּוֹת.", "רִיבָה.", "יָכוֹל", "יֵצְאוּ", "יְדֵי", "חוֹבָתָן", "בַּבִּיכּוּרִים.", "תַּלְמוּד", "לוֹמַר", "בְּכֹל", "מוֹשְׁבוֹתֵיכֶם", "תֹּאכְלוּ", "מַצּוֹת.", "מַצָּה", "הַנֶּאֱכֶלֶת", "בְּכָל", "מוֹשָׁב.", "יָצְאוּ", "בִּיכּוּרִים", "שֶׁאֵינָן", "נֶאֱכָלִין", "בְּכָל", "מוֹשָׁב.", "הָתִיבוּן.", "הֲרֵי", "מַעֲשֵׂר", "שֵׁינִי", "הֲרֵי", "הוּא", "נֶאֱכָל", "בְּכָל", "מוֹשָׁב.", "רָאוּי", "הוּא", "לְהִיפָּדוֹת", "וּלְהֵיאָכֵל", "בְּכָל", "מוֹשָׁב.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "מֵעַתָּה", "הַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שֵׁינִי", "טָמֵא", "כְרִבִּי", "יְהוּדָה.", "הוֹאִיל", "וְאֵינוֹ", "רָאוּי", "לְהִיִפָּדוֹת", "וּלְהֵיאָכֵל", "בְּכָל", "מוֹשָׁב", "אֵין", "יוֹצְאִין", "בּוֹ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בָּעֵי.", "[מֵעַתָּה]", "חַלַּת", "עִיסַּת", "מַעֲשֵׂר", "שֵׂינִי", "בִירוּשָׁלִַם.", "הוֹאִיל", "וְאֵינָהּ", "רָאוּיָה", "לְהִיפָּדוֹת", "וּלְהֵיאָכֵל", "בְּכָל", "מוֹשָׁב", "אֵין", "יוֹצְאִין", "בָּהּ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution7.drop 52).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution7.drop 63).take 2 = ["כְרִבִּי", "יְהוּדָה."]) else
  false

theorem whyRedemptionMatters (available : Prop) (redeemable : Prop) (qualifies : Prop) : (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (expanded «rabbi-shimon-b-lakish» available redeemable qualifies ∧ ¬literalTest available qualifies ↔ qualifies ∧ ¬available ∧ redeemable) := by
  refine ⟨by decide, ?_⟩
  unfold literalTest expanded at *
  grind

theorem remainingObjection (available : Prop) (redeemable : Prop) (qualifies : Prop) : (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬redeemable → (expanded «rabbi-shimon-b-lakish» available redeemable qualifies ↔ literalTest available qualifies) ∧ (¬available → expanded «rabbi-shimon-b-lakish» available redeemable qualifies → ¬qualifies)) := by
  refine ⟨by decide, ?_⟩
  unfold literalTest expanded at *
  grind

end Talmud.EveryDwellingPlace
