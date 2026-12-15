import VerifiedTalmud.Catalog
/-! 28a:10. The Gemara’s defense of Rav Ḥisda: one might think the soft skin combines with the tail only for impurity. The first flag marks the impurity context, the second food that kings eat. Priests eat their portions as kings eat, and kings do not eat tail skin, so one might say it does not count; the mishna teaches that it does. -/
namespace Talmud.TailSkinAndTheWayKingsEat
open Catalog

def words : List String := ["ורב", "חסדא", "איצטריך", "סד\"א", "ה\"מ", "לענין", "טומאה", "דרכיך", "מצטרף", "אבל", "הכא", "אימא", "(במדבר", "יח,", "ח)", "למשחה", "לגדולה", "כדרך", "שהמלכים", "אוכלין", "ולא", "עבידי", "מלכים", "דאכלי", "הכי", "אימא", "לא", "קמ\"ל"]

abbrev hypothesis (impurityContext kingsEatIt : Bool) : Bool := impurityContext || kingsEatIt

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 2 = ["דרכיך", "מצטרף"]) ∧
    (hypothesis true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 5 = ["ולא", "עבידי", "מלכים", "דאכלי", "הכי"]) ∧
    (hypothesis false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TailSkinAndTheWayKingsEat
