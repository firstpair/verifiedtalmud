import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:3–5. The third flag selects exertion as the deciding reason; here he did not exert himself. With the third flag false the answer turns on designation, and the fifths were designated. -/
namespace Talmud.AccumulatedFifthsAtonement
open Catalog

def paragraph3 : List String := ["בעי", "רב", "מנשיא", "בר", "גדא", "בכינוס", "חומשין", "מהו", "שיתכפר"]
def paragraph4 : List String := ["מי", "אמרינן", "אם", "תימצי", "לומר", "אדם", "מתכפר", "בשבח", "הקדש", "משום", "דקטרח", "קמיה", "אבל", "הכא", "דלא", "קטרח", "לא", "מתכפר"]
def paragraph5 : List String := ["או", "דלמא", "אם", "תימצי", "לומר", "אין", "אדם", "מתכפר", "בשבח", "הקדש", "משום", "דלא", "אפרשיה", "אבל", "הדין", "כינוס", "חומשין", "דאפרשיה", "איכא", "למימר", "מתכפר", "דאיבעי", "להו", "מתכפר", "בשבח", "הקדש", "או", "לא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev atones (exerted designated needsExertion : Bool) := if needsExertion then exerted else designated

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya-b-gada» then decide ((words.drop 2).take 3 = ["מנשיא", "בר", "גדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 21).take 6 = ["אבל", "הכא", "דלא", "קטרח", "לא", "מתכפר"]) ∧
    (atones false d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 40).take 8 = ["אבל", "הדין", "כינוס", "חומשין", "דאפרשיה", "איכא", "למימר", "מתכפר"]) ∧
    (atones e true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AccumulatedFifthsAtonement
