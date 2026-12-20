import VerifiedTalmud.Catalog
/-! 10:4:2. Compare the preceding wine and honey rescue with the desert case. Assume one sound vessel remains. Use the survival priority in the desert without drawing an inference about prices or compensation. Fix the same branch loss and use the stated exemption when workers customarily climb. Model the amount when liable as the assessed loss. -/
namespace Talmud.PreservingWaterInTheDesert
open Catalog

def words : List String := ["הלכה:", "זֶה", "בָא", "בְחָבִיתוֹ", "שֶׁלְּיַיִן", "כול׳.", "תַּנֵּי.", "שְׁנַיִם", "בַּמִּדְבָּר", "בְּיַד", "זֶה", "חָבִית", "מַיִם", "וּבְיַד", "זֶה", "חָבִית", "דְּבַשׁ.", "נִסְדַּק", "חָבִית", "מַיִם.", "תְּנַיי", "בֵּית", "דִּין", "הוּא", "שֶׁיִּשְׁפּוֹךְ", "זֶה", "דִבְשׁוֹ", "וְיַצִּיל", "אֶת", "מֵימָיו.", "שֶׁהַמַּיִם", "מְחַיֶיה", "בַמִּדְבָּר", "וְלֹא", "הַדְּבַשׁ.", "תַּנֵּי.", "פּוֹעֵל", "וְעָנִי", "שֶׁעָלוּ", "לְרֹאשׁ", "אִילָּן", "וְשִׁיבְּרוּ", "סוֹכָה.", "בִּזְמַן", "שֶׁדֶּרֶךְ", "פּוֹעֲלִין", "לַעֲלוֹת", "בָּאִילָּן", "פְּטוּרִין.", "וְאִם", "לָאו", "חַיָיבִין."]
def context10s4p1 : List String := ["משנה:", "זֶה", "בָא", "בְחָבִיתוֹ", "שֶׁל", "יַיִן", "וְזֶה", "בָא", "בְכַדּוֹ", "שֶׁל", "דְּבַשׁ.", "נִסְדְּקָה", "חָבִית", "שֶׁל", "דְּבַשׁ", "וְשָׁפַךְ", "זֶה", "אֶת", "יֵינוֹ", "וְהִצִּיל", "אֶת", "הַדְּבַשׁ", "לְתוֹכָהּ", "אֵין", "לוֹ", "אֶלָּא", "שְׂכָרוֹ.", "אִם", "אָמַר", "אַצִּיל", "אֶת", "שֶׁלָּךְ", "וְאַתָּה", "נוֹתֵן", "לִי", "דְמֵי", "שֶׁלִּי", "חַיָיב", "לִיתֵּן", "לוֹ."]


inductive Contents where
  | wine | honey | water
  deriving DecidableEq
def keep (desert : Bool) : Contents :=
  if desert then .water else .honey
def branch (customary : Bool) (loss : Nat) := if customary then 0 else loss

theorem reversingTheRescue (d : Bool) :
    ((context10s4p1.drop 15).take 8 = ["וְשָׁפַךְ", "זֶה", "אֶת", "יֵינוֹ", "וְהִצִּיל", "אֶת", "הַדְּבַשׁ", "לְתוֹכָהּ"] ∧
     (words.drop 24).take 6 = ["שֶׁיִּשְׁפּוֹךְ", "זֶה", "דִבְשׁוֹ", "וְיַצִּיל", "אֶת", "מֵימָיו."] ∧
     (words.drop 30).take 5 = ["שֶׁהַמַּיִם", "מְחַיֶיה", "בַמִּדְבָּר", "וְלֹא", "הַדְּבַשׁ."]) ∧
    ((keep d = .water ↔ d = true) ∧ keep (!d) ≠ keep d ∧ keep d ≠ .wine) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem customOfWorkers (n : Nat) :
    ((words.drop 43).take 6 = ["בִּזְמַן", "שֶׁדֶּרֶךְ", "פּוֹעֲלִין", "לַעֲלוֹת", "בָּאִילָּן", "פְּטוּרִין."] ∧
     (words.drop 49).take 3 = ["וְאִם", "לָאו", "חַיָיבִין."]) ∧
    (branch false n ≠ branch true n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [branch] <;> omega

end Talmud.PreservingWaterInTheDesert
