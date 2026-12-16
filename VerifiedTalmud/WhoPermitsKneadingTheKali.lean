import VerifiedTalmud.Catalog
/-! 155b:16. The first view bars kneading this roasted grain. The second permits only an altered method, here represented by small batches as explained on 156a. Rav Ḥisda introduces his identification here and names Rabbi Yosei son of Rabbi Yehuda at the opening of 156a. His explanation there leaves the ordinary all-at-once method outside the permission. -/
namespace Talmud.WhoPermitsKneadingTheKali
open Catalog

def words : List String := ["ת\"ר", "אין", "גובלין", "את", "הקלי", "וי\"א", "גובלין", "מאן", "י\"א", "א\"ר", "חסדא"]

abbrev knead888 (second smallBatches : Bool) := second && smallBatches

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 1 = ["חסדא"]) else
  false

theorem textualCase (small : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 6 = ["אין", "גובלין", "את", "הקלי", "וי\"א", "גובלין"]) ∧
    (knead888 false small ≠ knead888 true small ↔ small = true) := by
  refine ⟨by decide, ?_⟩
  cases small <;> decide

theorem consequence (second : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 4 = ["מאן", "י\"א", "א\"ר", "חסדא"]) ∧
    (knead888 second false = false ∧ knead888 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

end Talmud.WhoPermitsKneadingTheKali
