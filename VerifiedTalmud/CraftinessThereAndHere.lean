import VerifiedTalmud.Catalog
/-! 10:14:4–5. The first flag selects Rabbi Yehuda, the second the present case rather than the one cited from elsewhere. Each side permits in one case what it forbids in the other. The question is whether he removes both items or only the one already due for removal. -/
namespace Talmud.CraftinessThereAndHere
open Catalog

def paragraph4 : List String := ["תַּמָּן", "תַּנִּינָן.", "הִכְנִיס", "רֹאשׁוֹ", "וְנָתַן", "עַל", "תְּנוּךְ", "אָזְנוֹ.", "יָדוֹ", "וְנָתַן", "עַל", "בּוֹהֶן", "יָדוֹ.", "וְרַגְלוֹ", "וגו׳.", "מִחְלְפָה", "שִׁיטַּת", "רִבִּי", "יְהוּדָה.", "תַּמָּן", "הוּא", "אוֹמֵר.", "אָסוּר", "לְהַעֲרִים.", "וָכָא", "אוֹמֵר.", "מוּתָּר.", "תַּמָּן", "שֶׁמָּא", "יַכְנִיס", "רֹאשׁוֹ", "וְרוּבּוֹ", "וִיהֵא", "עָנוּשׁ", "כָּרֵת.", "בְּרַם", "הָכָא", "מִשּׁוּם", "מַכְנִיס", "כֵּלִים", "טְמֵאִים", "בַּשַּׁבָּת.", "מִחְלְפָא", "שִׁיטַּת", "דְּרַבָּנִין.", "תַּמָּן", "אָמְרִין.", "מוּתָּר", "לְהַעֲרִים.", "וָכָא", "אָמְרִין.", "אָסוּר", "לְהַעֲרִים.", "תַּמַּן", "דְּלָא", "יִסְאָב", "תִּיָה", "תְלָתָא", "זִימְנִין.", "בְּרַם", "הָכָא", "טוּמְאָה", "יְדוּעָה", "מִבִּפְנִים", "הִיא.", "אֶיפְשַׁר", "לָהּ", "לָצֵאת", "בְּלֹא", "שָׁהוּת.", "בְּלֹא", "טוּמְאָה.", "אָמַר", "לוֹ.", "מוּטָב", "לוֹ", "לַעֲבוֹר", "עַל", "מִצְוַת", "לֹא", "תַעֲשֶׂה", "שֶׁלֹּא", "בָאָת", "לְיָדוֹ", "מִמִּצְוַת", "לֹא", "תַעֲשֶׂה", "שֶׁבָּאָת", "לְפָנָיו."]
def paragraph5 : List String := ["הוֹצִיא", "מִמָּקוֹם", "שֶׁחַיָיבִין", "עָלָיו", "כָּרֵת", "וְנָפַל", "לְמָקוֹם", "שֶׁאֵין", "חַיָיבִין", "עָלָיו", "כָּרֵת", "כְּבָר", "נִרְאֵית", "לָצֵאת.", "מָצָא", "אַחֵר", "בְּצִידּוֹ", "מוֹצִיא", "אֶת", "שְׁנֵיהֶם", "אוֹ", "אֵינוֹ", "מוֹצִיא", "אֶלָּא", "אֵת", "שֶׁנִּרְאֶה", "לָצֵאת."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayActCraftily (yehuda here : Bool) := yehuda == here
abbrev removed (both : Bool) : Nat := if both then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["שִׁיטַּת", "רִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 3 = ["מִחְלְפָה", "שִׁיטַּת", "רִבִּי"]) ∧
    (mayActCraftily true false = false ∧ mayActCraftily true true = true ∧ mayActCraftily false false = true ∧ mayActCraftily false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 106).take 9 = ["מוֹצִיא", "אֶת", "שְׁנֵיהֶם", "אוֹ", "אֵינוֹ", "מוֹצִיא", "אֶלָּא", "אֵת", "שֶׁנִּרְאֶה"]) ∧
    (removed true = 2 ∧ removed false = 1 ∧ removed false < removed true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CraftinessThereAndHere
