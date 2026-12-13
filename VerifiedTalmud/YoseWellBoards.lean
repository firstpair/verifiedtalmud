import VerifiedTalmud.Catalog
/-! 2:1:2. After Rabbi Zeira’s report from Rabbi Elazar, Rabbi Yose compares widths. On that dimension, the ordinary threshold but not the special one is reached precisely at four or five whole handbreadths. For the two contrasting configurations in the passage, swapping the dominant lengths and adding two handbreadths transfers the ordinary width condition exactly. -/
namespace Talmud.YoseWellBoards
open Catalog

def words : List String := ["הלכה:", "עוֹשִׂין", "פַּסִּין", "לַבֵּירָאוֹת", "כול׳.", "לְפִי", "שֶׁהַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד", "הוּא", "עוֹשֶׁה", "דִיוֹמְדִין.", "אַבָל", "לֹא", "פְשׁוּטִין.", "אוֹף", "הוּא", "מוֹכִיחַ", "עַל", "עַצְמוֹ", "מִשּׁוּם", "הוֹלָכַת", "הַבְּאֵר.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "הִגִּיעוּךָ", "סוֹף", "תְּחוּמֵי", "שַׁבָּת", "עַד", "אֵיכָן", "הֵן.", "שֶׁאִם", "עָשָׂה", "כֵן", "בְּמָקוֹם", "אֶחָד", "וְחָזַר", "וְזָרַק", "אַרְבַּע", "אַמּוֹת", "בִּרְשׁוּת", "הָרַבִּים.", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹסֵה.", "לְפִי", "שֶׁבְּכָל", "מָקוֹם", "עוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ.", "וְכָאן", "הֵיקַלְתָּה", "עָלָיו", "שֶׁיְּהֵא", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד.", "הֶחֱמַרְתָּה", "עָלָיו", "בְּדָבָר", "אַחֵר.", "שֶׁבְּכָל", "מָקוֹם", "עוֹשֶׂה", "פַס", "שֶׁלְאַרְבַּע", "טְפָחִים", "וְכָאן", "עוֹשֶׂה", "פַס", "שֶׁלְשִׁשָּׁה", "טְפָחִים."]

def ordinary (standing gap width : Nat) := gap < standing ∧ 4 ≤ width
def special (standing gap width : Nat) := standing < gap ∧ 6 ≤ width

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 24).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר."]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 70).take 11 = ["שֶׁבְּכָל", "מָקוֹם", "עוֹשֶׂה", "פַס", "שֶׁלְאַרְבַּע", "טְפָחִים", "וְכָאן", "עוֹשֶׂה", "פַס", "שֶׁלְשִׁשָּׁה", "טְפָחִים."]) ∧
    ((ordinary 2 1 w ∧ ¬ special 1 2 w) ↔ w = 4 ∨ w = 5) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary special
  omega

theorem consequence (s g w : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 52).take 18 = ["שֶׁבְּכָל", "מָקוֹם", "עוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ.", "וְכָאן", "הֵיקַלְתָּה", "עָלָיו", "שֶׁיְּהֵא", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד.", "הֶחֱמַרְתָּה", "עָלָיו", "בְּדָבָר", "אַחֵר."]) ∧
    (ordinary s g w ↔ special g s (w+2)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary special
  omega

end Talmud.YoseWellBoards
