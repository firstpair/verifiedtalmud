import VerifiedTalmud.Catalog
/-! 4:6:1. Restrict the comparison to the listed articles. The planks, benches and utensils change status together. The following discussion distinguishes the stations in Shimon ben Eleazar’s statement. Use the further clause about accessories for the five articles alone. Test exactly what changes beyond the contents formula. -/
namespace Talmud.BathhouseContentsAndSupplies
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "הַמֶּרְחָץ", "לֹא", "מָכַר", "אֶת", "הַנְּסָרִין", "וְאֶת", "הַסַּפְסָלִים", "וְאֶת", "הַבּוֹלָנִיּוֹת.", "בִּזְמַן", "שֶׁאָמַר", "לוֹ", "הוּא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ", "הֲרֵי", "כולָּן", "מְכוּרִין.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "לֹא", "מָכַר", "לֹא", "אֶת", "הַמְּגוּרוֹת", "שֶׁל", "מַיִם", "וְלֹא", "אֶת", "אוֹצָרוֹת", "שֶׁל", "עֵצִים."]
def context4s6p2 : List String := ["הלכה:", "הַמּוֹכֵר", "אֶת", "הֶמֶּרְחָץ", "כול׳.", "תַּנֵּי.", "הַמּוֹכֵר", "אֶת", "הֶמֶּרְחָץ", "מָכַר", "בָּתִּים", "הַפְּנִימִין", "וְהַחִיצוֹנִים", "וּבְסִלִקֵי", "וְקָמִין", "וּבֵית", "הָאוֹרְיָרִין.", "אֲבָל", "לֹא", "הַמִּגְדָּלִין", "וְלֹא", "הַיּוֹרֶה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "מְקוֹם", "הַבַּלָּן", "מָכוּר", "וּמְקוֹם", "הָאוֹרְיָיר", "אֵינוֹ", "מָכוּר.", "בִּזְמַן", "שֶׁאָמַר", "לוֹ", "הִיא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ.", "אַף", "עַל", "פִּי", "שֶׁאָמַר", "לוֹ.", "הִיא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "לֹא", "מָכַר", "הַמְּגוּרוֹת", "שֶׁל", "מַיִם", "שֶׁמִּשְׁתַּמֵּשׁ", "בָּהֶן", "בֵּין", "בִּימוֹת", "הַחַמָּה", "בֵּין", "בִּימוֹת", "הַגְּשָׁמִים.", "וְלֹא", "בֵית", "הַכְנָסָה", "שֶׁלָּעֵצִים.", "אָמַר", "לוֹ.", "הִיא", "וּמְשַׁמְּשֶׁיהָ", "אֲנִי", "מוֹכֵר", "לָךְ.", "הֲרֵי", "כוּלָּן", "מְכוּרִין."]


inductive Formula where
  | building | contents | accessories
  deriving DecidableEq
inductive Item where
  | plank | bench | utensil | reservoir | woodStore
  deriving DecidableEq
def passes (s : Formula) (i : Item) :=
  match s with
  | .building => false
  | .contents => match i with
    | .reservoir | .woodStore => false
    | _ => true
  | .accessories => true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context4s6p2.drop 22).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר."]) else
  false

theorem movables (x : Item) :
    ((words.drop 4).take 8 = ["לֹא", "מָכַר", "אֶת", "הַנְּסָרִין", "וְאֶת", "הַסַּפְסָלִים", "וְאֶת", "הַבּוֹלָנִיּוֹת."] ∧
     (words.drop 15).take 7 = ["הוּא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ", "הֲרֵי", "כולָּן", "מְכוּרִין."]) ∧
    (passes .building x ≠ passes .contents x ↔ x = .plank ∨ x = .bench ∨ x = .utensil) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem supplies (x : Item) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (context4s6p2.drop 73).take 8 = ["הִיא", "וּמְשַׁמְּשֶׁיהָ", "אֲנִי", "מוֹכֵר", "לָךְ.", "הֲרֵי", "כוּלָּן", "מְכוּרִין."] ∧
     (words.drop 22).take 16 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "לֹא", "מָכַר", "לֹא", "אֶת", "הַמְּגוּרוֹת", "שֶׁל", "מַיִם", "וְלֹא", "אֶת", "אוֹצָרוֹת", "שֶׁל", "עֵצִים."]) ∧
    (passes .contents x ≠ passes .accessories x ↔ x = .reservoir ∨ x = .woodStore) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BathhouseContentsAndSupplies
