import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:10:1, 2:10:2. Compare a younger brother acting first, the suspicion case after release or conversion, and the distinct married-woman case as stated. The later exchange between Rav and Yose questions the evidence needed in the last case. Hold that threshold fixed. The rejected test requires no children ever. Compare absence of surviving children when firstborn is instead applied to the brother. Hold other eligibility conditions fixed. -/
namespace Talmud.PriorityAndEffectInLevirateMarriage
open Catalog

def paragraph1 : List String := ["משנה:", "מִצְוָה", "בַגָּדוֹל", "לְיַיבֶּם", "וְאִם", "קָדַם", "הַקָּטָן", "זָכָה.", "הַנִּטְעָן", "עַל", "הַשִּׁפְחָה", "וְנִשְׁתַּחְרְרָה", "אוֹ", "עַל", "הַנָּכְרִית", "וְנִתְגַּיְירָה", "הֲרֵי", "זֶה", "לֹא", "יִכְנוֹס", "וְאִם", "כָּנַס", "אֵין", "מוֹצִיאִין", "מִיָּדוֹ.", "הַנִּטְעָן", "עַל", "אֵשֶׁת", "אִישׁ", "וְהוֹצִיאוּהָ", "מִתַּחַת", "יָדוֹ", "אַף", "עַל", "פִּי", "שֶׁכָּנַס", "יוֹצִיא."]
def paragraph2 : List String := ["הלכה:", "מִצְוָה", "בַגָּדוֹל", "לְיַיבֶּם", "וְאִם", "קָדַם", "הַקָּטָן", "זָכָה", "כול׳.", "מִצְוָה", "בַגָּדוֹל", "לְיַיבֶּם.", "שֶׁנֶּאֱמָר", "וְהָיָה", "הַבְּכוֹר", "אֲשֶׁר", "תֵּלֵד.", "מַה", "אֲנָן", "קַיָימִין.", "אִם", "בְּנוֹלָד.", "יֹאמַר", "קִרְיָיא", "יָקוּם", "עַל", "שֵׁם", "אָבִיו", "הַמֵּת.", "אֶלָּא", "עַד", "שֶׁיְּהֵא", "הַנּוֹלָד", "בְּכוֹר.", "מֵעַתָּה", "אֲפִילוּ", "הָיוּ", "לוֹ", "בָנִים", "וּמֵתוּ", "וְאַחַר", "כָּךְ", "מֵת", "הוּא", "לֹא", "תִהְיֶה", "אִשְׁתּוֹ", "זְקוּקָה", "לְיִיבּוּם.", "וְיֹאמַר", "קִרְיָיה", "וּבָנִים", "לֹא", "הָיוּ", "לוֹ.", "אֶלָּא", "אִם", "אֵינוֹ", "עִנְיָין", "לַנּוֹלָד", "תְּנֵיהוּ", "עִנְיָין", "לַמְיַיבֶּם.", "מִצְוָה", "בַגָּדוֹל", "לְיַיבֶּם."]
def context2s10p3 : List String := ["הַנִּטְעָן", "עַל", "הַשִּׁפְחָה", "וְנִשְׁתַּחְרְרָה", "אוֹ", "עַל", "הַנָּכְרִית", "וְנִתְגַּיְירָה", "הֲרֵי", "זֶה", "לֹא", "יִכְנוֹס.", "קִידֵּשׁ", "כְּמִי", "שֶׁכָּנַס.", "אָמַר", "[מִדִּין]", "שֶׁלֹּא", "לִכְנוֹס", "וְכָנַס", "מוֹצִיאוֹ", "מִיָּדוֹ.", "גֵּירַשׁ", "מַהוּ", "שֶׁיַּחֲזִיר.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "לֹא", "נִמְצֵאת", "מוֹצִיא", "לִיזָה", "עַל", "בָּנֶיהָ.", "הַנִּטְעָן", "עַל", "אֵשֶׁת", "אִישׁ.", "רַב", "אָמַר", "בְּנִטְעָן", "בְּעֵדִים.", "רִבִּי", "יוֹסֵי", "בָּעֵי.", "אִם", "בְּנִטְעָן", "בְּעֵדִים", "בְּהָא", "תַנֵּי", "[וְהוֹצִיאָהּ]", "מִתַּחַת", "יָדוֹ.", "אַף", "עַל", "פִּי", "שֶׁכָּנַס", "יוֹצִיא.", "וּמִתַּחַת", "יְדֵי", "אַחֵר", "יְקַיֵים.", "אִם", "נִטְעָן", "בְּעֵדִים", "אֲפִילוּ", "מִתַּחַת", "יְדֵי", "אַחֵר", "יוֹצִיא.", "אֶלָּא", "כֵּן", "אֲנָן", "קַיָימִין", "בְּנִטְעָן", "שֶׁלֹּא", "בְעֵדִים", "[וְהוֹצִיאָהּ]", "מִתַּחַת", "יְדֵי", "אַחֵר", "יְקַיֵים."]
def words : List String := paragraph1 ++ paragraph2

inductive Situation where
  | younger | formerBond | allegation
  deriving DecidableEq
def preferred : Situation → Bool := fun _ => false
def stands : Situation → Bool
  | .allegation => false
  | _ => true
def childTest (hadChildren surviving : Bool) := !hadChildren && !surviving
def brotherTest (surviving : Bool) := !surviving

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context2s10p3.drop 39).take 4 = ["רַב", "אָמַר", "בְּנִטְעָן", "בְּעֵדִים."]) else
  if p = «yose-yev-allegation» then decide ((context2s10p3.drop 43).take 3 = ["רִבִּי", "יוֹסֵי", "בָּעֵי."]) else
  false

theorem effectAfterActing (s : Situation) :
    (inPassage «rav» = true ∧
     inPassage «yose-yev-allegation» = true ∧
     (words.drop 1).take 7 = ["מִצְוָה", "בַגָּדוֹל", "לְיַיבֶּם", "וְאִם", "קָדַם", "הַקָּטָן", "זָכָה."] ∧
     (words.drop 16).take 9 = ["הֲרֵי", "זֶה", "לֹא", "יִכְנוֹס", "וְאִם", "כָּנַס", "אֵין", "מוֹצִיאִין", "מִיָּדוֹ."] ∧
     (words.drop 32).take 5 = ["אַף", "עַל", "פִּי", "שֶׁכָּנַס", "יוֹצִיא."]) ∧
    (preferred s = false ∧ (stands s = false ↔ s = .allegation)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem earlierChildren (h s : Bool) :
    ((words.drop 71).take 15 = ["מֵעַתָּה", "אֲפִילוּ", "הָיוּ", "לוֹ", "בָנִים", "וּמֵתוּ", "וְאַחַר", "כָּךְ", "מֵת", "הוּא", "לֹא", "תִהְיֶה", "אִשְׁתּוֹ", "זְקוּקָה", "לְיִיבּוּם."] ∧
     (words.drop 92).take 8 = ["אֶלָּא", "אִם", "אֵינוֹ", "עִנְיָין", "לַנּוֹלָד", "תְּנֵיהוּ", "עִנְיָין", "לַמְיַיבֶּם."]) ∧
    (childTest h s ≠ brotherTest s ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.PriorityAndEffectInLevirateMarriage
