import VerifiedTalmud.Catalog
/-! 9:2:8. Compare the forceful wind formula to the one for gentle winds token by token. The first formula has four words and the second three. This distinguishes the readings in the given text. -/
namespace Talmud.BlessingsForForcefulAndGentleWinds
open Catalog

def words : List String := ["עַל", "הָרוּחוֹת", "מַהוּא", "אוֹמֵר.", "בָּרוּךְ", "שֶׁכֹּחוֹ", "מָלֵא", "עוֹלָם.", "מַתְנִיתָא", "בְּשֶׁבָּאִין", "בְּזַעַף.", "אֲבָל", "שֶׁבָּאִים", "בְּנַחַת", "אוֹמֵר", "בָּרוּךְ", "עוֹשֶׂה", "בְּרֵאשִׁית."]

abbrev blessing70 (forceful : Bool) := if forceful then (words.drop 4).take 4 else words.reverse.take 3 |>.reverse

theorem textualCase  :
    ((words.drop 4).take 7 = ["בָּרוּךְ", "שֶׁכֹּחוֹ", "מָלֵא", "עוֹלָם.", "מַתְנִיתָא", "בְּשֶׁבָּאִין", "בְּזַעַף."] ∧
     (words.drop 11).take 7 = ["אֲבָל", "שֶׁבָּאִים", "בְּנַחַת", "אוֹמֵר", "בָּרוּךְ", "עוֹשֶׂה", "בְּרֵאשִׁית."]) ∧
    ((blessing70 true).head? = (blessing70 false).head? ∧ (blessing70 true).tail ≠ (blessing70 false).tail) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 3 = ["מַתְנִיתָא", "בְּשֶׁבָּאִין", "בְּזַעַף."] ∧
     (words.drop 11).take 7 = ["אֲבָל", "שֶׁבָּאִים", "בְּנַחַת", "אוֹמֵר", "בָּרוּךְ", "עוֹשֶׂה", "בְּרֵאשִׁית."]) ∧
    (((blessing70 f).length = 4 ↔ f = true) ∧ ((blessing70 f).length = 3 ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BlessingsForForcefulAndGentleWinds
