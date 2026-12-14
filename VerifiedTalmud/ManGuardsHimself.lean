import VerifiedTalmud.Catalog
/-! 4a:17–18. A man is responsible for guarding himself, not someone else; so the phrase seems not to fit him. The first flag is a man; the second that another party owns the damager. He tells the reciter to teach that man’s safeguarding is on himself, while the owner guards his animals. -/
namespace Talmud.ManGuardsHimself
open Catalog

def paragraph17 : List String := ["ושמירתן", "עליך", "אדם", "שמירת", "גופו", "עליו", "הוא"]
def paragraph18 : List String := ["ולטעמיך", "הא", "דתני", "קרנא", "ארבעה", "אבות", "נזיקין", "ואדם", "אחד", "מהן", "אדם", "שמירת", "גופו", "עליו", "הוא", "אלא", "כדאמר", "ליה", "רבי", "אבהו", "לתנא", "תני", "אדם", "שמירת", "גופו", "עליו"]

def words : List String := paragraph17 ++ paragraph18
abbrev ownerGuards (isMan hasOwner : Bool) := !isMan && hasOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 25).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 7 = ["ושמירתן", "עליך", "אדם", "שמירת", "גופו", "עליו", "הוא"]) ∧
    (ownerGuards true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 28).take 5 = ["תני", "אדם", "שמירת", "גופו", "עליו"]) ∧
    (ownerGuards false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ManGuardsHimself
