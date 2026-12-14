import VerifiedTalmud.Catalog
/-! 149a:3. Twelve thousands. Issur has no catalog entry. The model requires both conception and birth after conversion for ordinary inheritance. That requirement is the background of the case and is assumed. -/
namespace Talmud.IssurTwelveThousand
open Catalog

def words : List String := ["איבעיא", "להו", "שכיב", "מרע", "שהודה", "מהו", "ת\"ש", "דאיסור", "גיורא", "הוה", "ליה", "תריסר", "אלפי", "זוזי", "בי", "רבא", "רב", "מרי", "בריה", "הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה", "הואי", "ובי", "רב", "הוה"]

abbrev heir (conceivedInHoliness bornInHoliness : Bool) := conceivedInHoliness && bornInHoliness

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 2 = ["בי", "רבא"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 16).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (t z : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 11).take 3 = ["תריסר", "אלפי", "זוזי"]) ∧
    (t = 12 → z = t * 1000 → z = 12000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 19).take 5 = ["הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה"]) ∧
    (heir false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.IssurTwelveThousand
