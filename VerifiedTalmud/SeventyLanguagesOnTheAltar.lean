import VerifiedTalmud.Catalog
/-! 7:5:1. Treat the removal of the stones as a separate step from bringing them. Count one rendering of each selected Torah unit in each language. This does not assume equal word counts across languages. -/
namespace Talmud.SeventyLanguagesOnTheAltar
open Catalog

def words : List String := ["משנה:", "וְאַחַר", "כָּךְ", "הֵבִיאוּ", "אֶת", "הָאֲבָנִים", "וּבָנוּ", "אֶת", "הַמִּזְבַּחֵ", "וְסָדוּהוּ", "בַסִּיד", "וְכָתְבוּ", "עָלָיו", "אֶת", "כָּל", "דִּבְרֵי", "הַתּוֹרָה", "הַזֹּאת", "בְּשִׁבְעִים", "לָשׁוֹן", "שֶׁנֶּאֱמַר", "בַּאֵר", "הֵיטֵב", "וְנָטְלוּ", "אֶת", "הָאֲבָנִים", "וּבָאוּ", "וְלָנוּ", "בִמְקוֹמָן."]

inductive Step1212 where
  | bring | build | lime | write | remove | lodge
  deriving DecidableEq
open Step1212
abbrev steps1212 := [bring,build,lime,write,remove,lodge]
abbrev renderings1212 (units : Nat) := 70 * units

theorem textualCase  :
    ((words.drop 3).take 10 = ["הֵבִיאוּ", "אֶת", "הָאֲבָנִים", "וּבָנוּ", "אֶת", "הַמִּזְבַּחֵ", "וְסָדוּהוּ", "בַסִּיד", "וְכָתְבוּ", "עָלָיו"] ∧
     (words.drop 23).take 6 = ["וְנָטְלוּ", "אֶת", "הָאֲבָנִים", "וּבָאוּ", "וְלָנוּ", "בִמְקוֹמָן."]) ∧
    ((steps1212.drop 2).take 3 = [lime,write,remove]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 11).take 9 = ["וְכָתְבוּ", "עָלָיו", "אֶת", "כָּל", "דִּבְרֵי", "הַתּוֹרָה", "הַזֹּאת", "בְּשִׁבְעִים", "לָשׁוֹן"]) ∧
    (renderings1212 n = n + 69*n) := by
  refine ⟨by decide, ?_⟩
  unfold renderings1212; omega

end Talmud.SeventyLanguagesOnTheAltar
