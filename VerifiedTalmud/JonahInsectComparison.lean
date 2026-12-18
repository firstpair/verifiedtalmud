import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:13. Represent the reply by the single feature it invokes, whether the organism is within the substance itself. If two cases each match the date example on this feature, they cannot be distinguished from each other by that feature. -/
namespace Talmud.JonahInsectComparison
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹנָה", "רִבִּי", "הוֹשַׁעְיָה", "בָּעֵי", "מַה", "בֵינָהּ", "לְבֵין", "זִיזִין", "שֶׁבָּעֲדָשִׁין", "לִיתוּשִׁים", "שֶׁבַּכְּלֵיסִים.", "לְתוֹלָעִים", "שֶׁבַּתְּמָרִים", "וּבַגְּרוֹגְרוֹת.", "תַּמָּן", "בְּגוּפֵיהֶן", "הֵן.", "בְּרַם", "הָכָא", "אֵינוֹ", "בְגוּפוֹ."]

abbrev analogous (internalA internalB : Bool) := internalA == internalB

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 2).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הוֹשַׁעְיָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 6 = ["אָמַר", "רִבִּי", "יוֹנָה", "רִבִּי", "הוֹשַׁעְיָה", "בָּעֵי"] ∧
     (words.drop 16).take 7 = ["תַּמָּן", "בְּגוּפֵיהֶן", "הֵן.", "בְּרַם", "הָכָא", "אֵינוֹ", "בְגוּפוֹ."]) ∧
    (analogous true b = false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 3 = ["לְתוֹלָעִים", "שֶׁבַּתְּמָרִים", "וּבַגְּרוֹגְרוֹת."]) ∧
    (analogous true a = true → analogous true b = true → analogous a b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JonahInsectComparison
