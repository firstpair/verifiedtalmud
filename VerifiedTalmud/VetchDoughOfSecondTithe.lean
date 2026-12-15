import VerifiedTalmud.Catalog
/-! 2:2:5–6. The first flag marks taking it out to make dough, the second bringing it back. With both the leniency applies. It is everybody’s opinion: here they were lenient only for vetch, and only for dough of second tithe. The first flag marks vetch, the second dough of second tithe. He is taken to be the Tanna Rabban Shimon ben Gamliel of the Mishnah. -/
namespace Talmud.VetchDoughOfSecondTithe
open Catalog

def paragraph5 : List String := ["כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר", "כְּדֵי", "לַעֲשׂוֹת", "וְלַחֲזוֹר."]
def paragraph6 : List String := ["מַתְנִיתָא", "דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אַף", "הַפֵּירוֹת", "נִכְנָסִין", "וְיוֹצְאִין.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "הָכָא", "קַל", "הוּא", "שֶׁהֵיקִלוּ", "בְכַרְשִׁינִים", "וּבִלְבָד", "בְּעִיסָה", "שֶׁלְכַרְשִׁינִים.", "וּבִלְבַד", "עִיסָה", "שֶׁלְמַעֲשֵׂר", "שֵׁינִי."]

def words : List String := paragraph5 ++ paragraph6
abbrev enterAndReturn (toMakeDough returns : Bool) : Bool := toMakeDough && returns
abbrev mayLeave (vetch secondTitheDough : Bool) : Bool := vetch && secondTitheDough

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 4 = ["כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר"]) ∧
    (enterAndReturn true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 5 = ["הָכָא", "קַל", "הוּא", "שֶׁהֵיקִלוּ", "בְכַרְשִׁינִים"]) ∧
    (mayLeave true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VetchDoughOfSecondTithe
