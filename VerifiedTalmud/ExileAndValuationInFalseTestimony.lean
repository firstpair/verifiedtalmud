import VerifiedTalmud.Catalog
/-! 1:1:7–8. Bar Pedaiah excludes the witnesses from exile. The separate valuation clause excludes automatic face value, while allowing a positive payment. Use an illustrative market bid of sixty on a face value of two hundred. Treat the bid for the contingent interest as given. The cap does not bind under the discount premise. No mortality probabilities are assumed. -/
namespace Talmud.ExileAndValuationInFalseTestimony
open Catalog

def paragraph7 : List String := ["בַּר", "פְּדָיָיה", "אָמַר.", "הוּא", "יָנוּס", "לֹא", "זוּמְמָיו."]
def paragraph8 : List String := ["וְאֵין", "מְשַׁלְּמִין", "כָּל", "הַכְּתוּבָּה", "אֲבָל", "מְשַׁלְּמִין", "הֵן", "טוֹבַת", "הֲנָיָית", "כְּתוּבָּה.", "כֵּיצַד.", "אוֹמְרִים", "כַּמָּה", "אָדָם", "רוֹצֶה", "לִיתֵּן", "בִּכְתוּבָּתָהּ", "שֶׁלָּזוֹ", "שֶׁמָּא", "תָמוּת", "בְּחַיֵּי", "בַעֲלָהּ", "וְיִירָשֶׁנָּה", "בַעֲלָה", "אוֹ", "שֶׁמָּא", "יָמוּת", "בַּעֲלָהּ", "בְּחַיֶיהָ", "וְיִרַשׁ", "הֲלָה", "אֶת", "כְּתוּבָּתָהּ.", "לְפִיכָך", "הוּא", "מְשַׁלֵּם."]

def words : List String := paragraph7 ++ paragraph8
abbrev compensation71 (face market : Nat) := min face market

def inPassage (p : Person) : Bool :=
  if p = «bar-pedaiah» then decide ((words.drop 0).take 2 = ["בַּר", "פְּדָיָיה"]) else
  false

theorem textualCase  :
    (inPassage «bar-pedaiah» = true ∧
     (words.drop 0).take 7 = ["בַּר", "פְּדָיָיה", "אָמַר.", "הוּא", "יָנוּס", "לֹא", "זוּמְמָיו."] ∧
     (words.drop 7).take 10 = ["וְאֵין", "מְשַׁלְּמִין", "כָּל", "הַכְּתוּבָּה", "אֲבָל", "מְשַׁלְּמִין", "הֵן", "טוֹבַת", "הֲנָיָית", "כְּתוּבָּה."]) ∧
    (compensation71 200 60 = 60 ∧ 0 < compensation71 200 60 ∧ compensation71 200 60 < 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m f : Nat) :
    (inPassage «bar-pedaiah» = true ∧
     (words.drop 19).take 6 = ["כַּמָּה", "אָדָם", "רוֹצֶה", "לִיתֵּן", "בִּכְתוּבָּתָהּ", "שֶׁלָּזוֹ"] ∧
     (words.drop 25).take 6 = ["שֶׁמָּא", "תָמוּת", "בְּחַיֵּי", "בַעֲלָהּ", "וְיִירָשֶׁנָּה", "בַעֲלָה"] ∧
     (words.drop 31).take 5 = ["אוֹ", "שֶׁמָּא", "יָמוּת", "בַּעֲלָהּ", "בְּחַיֶיהָ"]) ∧
    (m < f → compensation71 f m = m ∧ compensation71 f m < f) := by
  refine ⟨by decide, ?_⟩
  unfold compensation71
  omega

end Talmud.ExileAndValuationInFalseTestimony
