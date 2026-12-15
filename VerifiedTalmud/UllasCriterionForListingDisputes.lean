import VerifiedTalmud.Catalog
/-! 11b:14. The proposed selection criterion excludes live disputes. With ordinary opposition the criterion tracks the disagreement. For purposes of this list the answer sets aside opposition coming solely from Beit Shammai against Beit Hillel. -/
namespace Talmud.UllasCriterionForListingDisputes
open Catalog

def words : List String := ["ועולא", "מאי", "טעמא", "לא", "אמר", "הא", "בפלוגתא", "לא", "קא", "מיירי", "הנך", "נמי", "פלוגתא", "נינהו", "בית", "שמאי", "במקום", "בית", "הלל", "אינה", "משנה"]

abbrev liveDispute (opposition onlyShammai : Bool) := opposition && !onlyShammai

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["ועולא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 6).take 4 = ["בפלוגתא", "לא", "קא", "מיירי"] ∧
     (words.drop 10).take 4 = ["הנך", "נמי", "פלוגתא", "נינהו"]) ∧
    (liveDispute o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 14).take 7 = ["בית", "שמאי", "במקום", "בית", "הלל", "אינה", "משנה"]) ∧
    (liveDispute o true = false ∧ liveDispute true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.UllasCriterionForListingDisputes
