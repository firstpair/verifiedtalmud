import VerifiedTalmud.Catalog
/-! 8:1:6. Treat earlier blessings as having smaller positions. The three objections to a starting point for a single cup form an impossible strict cycle. The resolution puts the meal first, the day second and wine third. With positions one through three this determines the whole order. -/
namespace Talmud.OneCupPriorityCycle
open Catalog

def words : List String := ["וְקַשְׁיָא", "עַל", "דְּבֵית", "שַׁמַּאי", "בְּלֵילֵי", "שַׁבָּת", "הֵיךְ", "עֲבִידָה.", "הָיָה", "יוֹשֵׁב", "וְאוֹכֵל", "בְּעֶרֶב", "שַׁבָּת", "וְחָשְׁכָה", "לֵילֵי", "שַׁבָּת", "וְאֵין", "שָׁם", "אֶלָּא", "אוֹתוֹ", "הַכּוֹס", "אַתְּ", "אָמַר", "מֵנִיחוֹ", "לְאַחַר", "הַמָּזוֹן", "וּמְשַׁלְשֵׁל", "כּוּלָּם", "עָלָיו.", "מַה", "נַפְשֵׁךְ", "יְבָרֵךְ", "עַל", "הַיּוֹם", "הַמָּזוֹן", "קוֹדֶם.", "יְבָרֵךְ", "עַל", "הַמָּזוֹן", "הַיַּיִן", "קוֹדֶם.", "יְבָרֵךְ", "עַל", "הַיַּיִן", "הַיּוֹם", "קוֹדֵם.", "נִשְׁמְעִינָהּ", "מִן", "הֲדָא.", "בָּא", "לָהֶן", "יַיִן", "אַחַר", "הַמָּזוֹן", "וְאֵין", "שָׁם", "אֶלָּא", "אוֹתוֹ", "הַכּוֹס.", "אָמַר", "רִבִּי", "בָּא", "עַל", "יְדֵי", "שֶׁהוּא", "בְּרָכָה", "קְטַנָּה", "שֶׁמָּא", "יִשְׁכַּח", "וְיִשְׁתֶּה.", "בְּרַם", "הָכָא", "מִכֵּיוָן", "שֶׁהוּא", "מְשַׁלְּשָׁהּ", "עַל", "יְדֵי", "הַכּוֹס", "אֵינוֹ", "שֹׁכֵחַ.", "כֵּיצַד", "יַעֲשׂוּ", "עַל", "דִּבְרֵי", "בֵית", "שַׁמַּאי", "יְבָרֵךְ", "עַל", "הַמָּזוֹן", "תְּחִילָּה", "וְאַחַר", "כַּךְ", "מְבָרַךְ", "עַל", "הַיּוֹם", "וְאַחַר", "כַּךְ", "עַל", "הַיַּיִן."]

def initial (food day wine : Nat) := food < day ∧ day < wine ∧ wine < food
def finalOrder (food day wine : Nat) := food < day ∧ day < wine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 60).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase (f d w : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 31).take 5 = ["יְבָרֵךְ", "עַל", "הַיּוֹם", "הַמָּזוֹן", "קוֹדֶם."] ∧
     (words.drop 36).take 5 = ["יְבָרֵךְ", "עַל", "הַמָּזוֹן", "הַיַּיִן", "קוֹדֶם."] ∧
     (words.drop 41).take 5 = ["יְבָרֵךְ", "עַל", "הַיַּיִן", "הַיּוֹם", "קוֹדֵם."]) ∧
    (¬ initial f d w) := by
  refine ⟨by decide, ?_⟩
  unfold initial
  omega

theorem consequence (f d w : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 86).take 13 = ["יְבָרֵךְ", "עַל", "הַמָּזוֹן", "תְּחִילָּה", "וְאַחַר", "כַּךְ", "מְבָרַךְ", "עַל", "הַיּוֹם", "וְאַחַר", "כַּךְ", "עַל", "הַיַּיִן."]) ∧
    (1 ≤ f → w ≤ 3 → finalOrder f d w → f = 1 ∧ d = 2 ∧ w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold finalOrder
  omega

end Talmud.OneCupPriorityCycle
