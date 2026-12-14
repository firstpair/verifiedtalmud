import VerifiedTalmud.Catalog
/-! 1:10:2. The first flag marks a town whose majority may marry into the priesthood, the second a girl violated while drawing water. The Mishnah’s rule, assumed here, lets her marry a priest when the majority there are fit. The first flag marks a girl going to draw water, the second the spring of Sepphoris. It happened at the spring of Sepphoris. -/
namespace Talmud.AtTheSpringOfSepphoris
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹסֵי", "מַעֲשֶׂה", "בְתִינוֹקֶת", "כול׳.", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "כְּהָן", "קְרֵונֵה", "שֶׁלְּצִיפּוֹרִין", "הֲוָה", "עוֹבְדָא."]

abbrev mayMarryPriest (majorityFit violated : Bool) := !violated || majorityFit
abbrev wentForWater (drawing atSpring : Bool) := drawing && atSpring

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "מַעֲשֶׂה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 3 = ["רַב", "יְהוּדָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "מַעֲשֶׂה", "בְתִינוֹקֶת"]) ∧
    (mayMarryPriest true true = true ∧ mayMarryPriest false true = false ∧ mayMarryPriest m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["כְּהָן", "קְרֵונֵה", "שֶׁלְּצִיפּוֹרִין", "הֲוָה", "עוֹבְדָא."]) ∧
    (wentForWater true true = true ∧ wentForWater false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AtTheSpringOfSepphoris
