import VerifiedTalmud.Catalog
/-! 30a:6. The first flag marks cooked wine, the second wine mixed with water. Cooked wine is not subject to the prohibition of exposed liquids. Rabbi Ḥiyya is the Tanna Rabbi Ḥiyya the Great. Mixed wine likewise is not subject to it; only plain unmixed, uncooked wine is forbidden when left uncovered. Rav Adda bar Ahava is left unnamed because the catalog has two identical entries for him. -/
namespace Talmud.CookedAndMixedWineLeftUncovered
open Catalog

def words : List String := ["אמתיה", "דרבי", "חייא", "איגלויי", "לה", "ההוא", "חמרא", "מבשלא", "אתיא", "לקמיה", "דר'", "חייא", "אמר", "לה", "הרי", "אמרו", "יין", "מבושל", "אין", "בו", "משום", "גילוי", "שמעיה", "דרב", "אדא", "בר", "אהבה", "איגלי", "ליה", "חמרא", "מזיגא", "א\"ל", "הרי", "אמרו", "יין", "מזוג", "אין", "בו", "משום", "גילוי"]

abbrev forbiddenIfExposed (cooked mixed : Bool) : Bool := !cooked && !mixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["דרבי", "חייא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 8 = ["הרי", "אמרו", "יין", "מבושל", "אין", "בו", "משום", "גילוי"]) ∧
    (forbiddenIfExposed true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 32).take 8 = ["הרי", "אמרו", "יין", "מזוג", "אין", "בו", "משום", "גילוי"]) ∧
    (forbiddenIfExposed c true = false ∧ forbiddenIfExposed false false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CookedAndMixedWineLeftUncovered
