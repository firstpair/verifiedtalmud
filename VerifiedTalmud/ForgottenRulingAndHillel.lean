import VerifiedTalmud.Catalog
/-! 19:1:9. Reading the two cycles as seven years each, Rabbi Avin’s premise allows at most fourteen years to the next occurrence of the fourteenth on Shabbat. The explanation appeals to the honor of Hillel. The bound is assumed from the passage. Under the stated two-cycle premise, the number of intervening non-occurrence years before the next positive occurrence is at most thirteen. This is a consequence of the premise, not a calendar reconstruction. -/
namespace Talmud.ForgottenRulingAndHillel
open Catalog

def words : List String := ["רִבִּי", "זְעִירָה", "בְּשֵׁם", "רִבִּי", "אֶלְעָזָר.", "כָּל", "תּוֹרָה", "שֶׁאֵין", "לָהּ", "בֵֶּית", "אָב", "אֵינָהּ", "תּוֹרָה.", "תַּמָּן", "תַּנִּינָן.", "רָכַב", "עָלֶיהָ.", "נִשְׁעַן", "עָלֶיהָ.", "נִתְלָה", "עָלֶיהָ.", "עָבַר", "בָּהּ", "נָהָר.", "קִיפֵּל", "עָלֶיהָ", "הַמּוֹסֵירָה.", "נָתַן", "טַלִּיתוֹ", "עָלֶיהָ.", "פְּסוּלָה.", "הָדָא", "יַלְפַּה", "מֵהַהִיא", "וְהַהִיא", "יַלְפַּה", "מֵהָדָא.", "הָדָא", "יַלְפַּה", "מֵהַהִיא.", "שֶׁאִם", "תָּלָה", "בָהּ", "סַכִּין", "לְשׁוֹחֲטָהּ", "כְשֵׁירְה.", "וְהַהִיא", "יַלְפַּה", "מֵהָדָא.", "שֶׁכָּל", "עֲבוֹדָה", "שֶׁהִיא", "לְשֵׁם", "קֳדָשִׁים", "אֵינָהּ", "עֲבוֹדָה.", "וְיַתִּירוּ", "לָהֶן", "עַל", "יְדֵי", "חוֹלָה.", "אֶלָּא", "כְּרִבִּי", "אִמִּי.", "וַאֲפִילוּ", "תֵימַר", "כְּרִבִּי", "סִימוֹן.", "כְּשֵׁם", "שֶׁנֶּעֶלְמָה", "זוֹ", "כָךְ", "נֶעֶלְמָה", "זוֹ.", "אָמַר", "רִבִּי", "אַבִּין.", "וַהֲלֹא", "אֵי", "אֶיפְשַׁר", "לִשְׁנֵי", "שָׁבוּעוֹת", "שֶׁלֹּא", "חָל", "אָרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בְּשַּׁבָּת.", "וְלָמָּה", "נֶעֶלְמָה", "הֲלָכָה", "מֵהֶן.", "כְּדֵי", "לִיתֵּן", "גְּדוּלָּה", "לְהִלֵּל."]

def inTwoCycles (gap : Nat) := gap ≤ 2*7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 75).take 2 = ["רִבִּי", "אַבִּין."]) else
  if p = «hillel» then decide ((words.drop 95).take 1 = ["לְהִלֵּל."]) else
  false

theorem textualCase (g n : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 78).take 10 = ["אֵי", "אֶיפְשַׁר", "לִשְׁנֵי", "שָׁבוּעוֹת", "שֶׁלֹּא", "חָל", "אָרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בְּשַּׁבָּת."] ∧
     (words.drop 92).take 4 = ["כְּדֵי", "לִיתֵּן", "גְּדוּלָּה", "לְהִלֵּל."]) ∧
    (inTwoCycles g → 14 < n → g < n) := by
  refine ⟨by decide, ?_⟩
  unfold inTwoCycles
  omega

theorem consequence (g : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 80).take 8 = ["לִשְׁנֵי", "שָׁבוּעוֹת", "שֶׁלֹּא", "חָל", "אָרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בְּשַּׁבָּת."] ∧
     (words.drop 88).take 4 = ["וְלָמָּה", "נֶעֶלְמָה", "הֲלָכָה", "מֵהֶן."]) ∧
    (0 < g → (inTwoCycles g ↔ g-1 ≤ 13)) := by
  refine ⟨by decide, ?_⟩
  unfold inTwoCycles
  omega

end Talmud.ForgottenRulingAndHillel
