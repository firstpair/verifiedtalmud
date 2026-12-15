import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:9–10. None leaves the material unspecified. Apply the status qualification to a distinguished donor for whom gold is fitting. Yirmatya’s mother makes the vow. Her daughter supplies the weight, so using the mother’s weight would agree only if both weights coincided. -/
namespace Talmud.YirmatyasWeightAndHerMothersVow
open Catalog

def paragraph9 : List String := ["מעשה", "באמה", "של", "ירמטיא", "וכו':", "מעשה", "לסתור"]
def paragraph10 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "ואם", "אדם", "חשוב", "הוא", "אף", "ע\"ג", "דלא", "פריש", "לפי", "כבודו", "אמרינן", "ומעשה", "באמה", "של", "ירמטיא", "שאמרה", "משקל", "בתי", "עלי", "ועלתה", "לירושלים", "ושקלוה", "ונתנה", "משקלה", "זהב"]

def words : List String := paragraph9 ++ paragraph10
inductive Metal where | gold | silver deriving DecidableEq
abbrev choose (specified : Option Metal) (distinguished : Bool) (fitting : Metal) := if distinguished then specified.orElse (fun _ => some fitting) else specified
abbrev payment (daughterWeight : Nat) := (choose none true .gold,daughterWeight)

def inPassage (p : Person) : Bool :=
  if p = «yirmatya» then decide ((words.drop 1).take 3 = ["באמה", "של", "ירמטיא"]) else
  false

theorem textualCase  :
    (inPassage «yirmatya» = true ∧
     (words.drop 0).take 7 = ["מעשה", "באמה", "של", "ירמטיא", "וכו':", "מעשה", "לסתור"] ∧
     (words.drop 11).take 11 = ["ואם", "אדם", "חשוב", "הוא", "אף", "ע\"ג", "דלא", "פריש", "לפי", "כבודו", "אמרינן"]) ∧
    (choose none true .gold = some .gold ∧ choose none false .gold = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d m : Nat) :
    (inPassage «yirmatya» = true ∧
     (words.drop 26).take 4 = ["שאמרה", "משקל", "בתי", "עלי"] ∧
     (words.drop 32).take 4 = ["ושקלוה", "ונתנה", "משקלה", "זהב"]) ∧
    (payment d = (some .gold,m) ↔ d = m) := by
  refine ⟨by decide, ?_⟩
  simp [payment, choose]

end Talmud.YirmatyasWeightAndHerMothersVow
