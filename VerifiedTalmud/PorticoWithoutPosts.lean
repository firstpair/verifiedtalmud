import VerifiedTalmud.Catalog
/-! 18a:16. The first flag marks posts on the open side; the second selects Abaye’s view. Abaye rules it fit and Rava unfit. -/
namespace Talmud.PorticoWithoutPosts
open Catalog

def words : List String := ["אתמר", "סיכך", "על", "גבי", "אכסדרה", "שיש", "לה", "פצימין", "כשרה", "שאין", "לה", "פצימין", "אביי", "אמר", "כשרה", "ורבא", "אמר", "פסולה", "אביי", "אמר", "כשרה"]

abbrev fit (posts abayeView : Bool) : Bool := posts || abayeView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 4 = ["אביי", "אמר", "כשרה", "ורבא"]) else
  if p = «rava» then decide ((words.drop 15).take 3 = ["ורבא", "אמר", "פסולה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["אכסדרה", "שיש", "לה", "פצימין", "כשרה"]) ∧
    (fit true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 9 = ["שאין", "לה", "פצימין", "אביי", "אמר", "כשרה", "ורבא", "אמר", "פסולה"]) ∧
    (fit false true = true ∧ fit false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PorticoWithoutPosts
