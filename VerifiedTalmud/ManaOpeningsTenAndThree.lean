import VerifiedTalmud.Catalog
/-! 4:2:9. With the solid portion predominant, the stated opening table distinguishes the point facing the solid portion beyond ten. This tests the table before the later objections. The response about the reeds treats less than three as closed. In whole units two is the last width for which one more unit changes that classification. -/
namespace Talmud.ManaOpeningsTenAndThree
open Catalog

def words : List String := ["נִמְצֵאת", "אָמַר", "לְעִנְיַין", "כִּלְאַיִם", "כָּל", "הַפָּחוֹת", "מִשְּׁלֹשָׁה", "כְסָתוּם.", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץּ", "רָבָה", "עַל", "הָעוֹמֵד", "אָסוּר.", "מֵאַרְבַּע", "וְעַד", "עֶשֶׂר", "אִם", "עוֹמֵד", "מְרוּבָּה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "פָּרוּץ", "מְרוּבָּה", "עַל", "הָעוֹמֵד", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר.", "יוֹתֵר", "מֵעֶשֶׂר", "אַף", "עַל", "פִּי", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר.", "לְעִנְיַין", "שַׁבָּת", "כָּל", "הָפָּחוֹת", "מִשְּׁלֹשָׁה", "כְסָתוּם.", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה", "מֵאַרְבָּעָה", "וְעַד", "עֶשֶׂר", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד", "אָסוּר.", "יֶתֶר", "מֵעֶשֶׂר", "אַף", "עַל", "פִּי", "שֶׁעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "אָסוּר.", "רִבִּי", "חֲנַנְיָה", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לֵית", "כָּאן", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה.", "יֵשׁ", "כָּאן", "פִּירְצָה", "שְׁלֹשָׁה", "אֵין", "כָּאן", "מְקוֹם", "אַרְבָּעָה.", "מָתִיב", "רִבִּי", "מָנָא", "וְהָתַנִּינָן", "מַקִּיפִין", "בְּקָנִים", "וְקָנֶה", "יֵשׁ", "לוֹ", "מָקוֹם.", "אָמַר", "לֵיהּ", "לֹא", "תְתִיבֵינִי", "פָּחוֹת", "מִשְּׁלֹשָׁה", "שֶׁכָּל", "הַפָּחוֹת", "מִשְּׁלֹשָׁה", "כְסָתוּם", "הוּא.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב", "מִכָּל", "מָקוֹם", "מִכֵּיוָן", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר."]

def sabbath (width : Nat) := width ≤ 10
def planting (width : Nat) (facingSolid : Bool) := width ≤ 10 ∨ facingSolid = true
def sealed (width : Nat) := width < 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 94).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 99).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 115).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 43).take 12 = ["יוֹתֵר", "מֵעֶשֶׂר", "אַף", "עַל", "פִּי", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר."] ∧
     (words.drop 82).take 10 = ["יֶתֶר", "מֵעֶשֶׂר", "אַף", "עַל", "פִּי", "שֶׁעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "אָסוּר."]) ∧
    ((planting w true ∧ ¬ planting w false ∧ ¬ sabbath w) ↔ 11 ≤ w) := by
  refine ⟨by decide, ?_⟩
  simp [planting, sabbath] <;> omega

theorem consequence (w : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 114).take 10 = ["מָתִיב", "רִבִּי", "מָנָא", "וְהָתַנִּינָן", "מַקִּיפִין", "בְּקָנִים", "וְקָנֶה", "יֵשׁ", "לוֹ", "מָקוֹם."] ∧
     (words.drop 130).take 5 = ["שֶׁכָּל", "הַפָּחוֹת", "מִשְּׁלֹשָׁה", "כְסָתוּם", "הוּא."]) ∧
    ((sealed w ∧ ¬ sealed (w+1)) ↔ w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold sealed
  omega

end Talmud.ManaOpeningsTenAndThree
