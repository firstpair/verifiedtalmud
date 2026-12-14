import VerifiedTalmud.Catalog
/-! 91a:8–9. The number is the depth in handbreadths, the flag says the animal died. Ten handbreadths can kill; a shallower pit brings liability only for injury. From one to ten handbreadths there is no death but there is injury, so any depth from one handbreadth up brings liability for injury. -/
namespace Talmud.PitLessThanTenHandbreadths
open Catalog

def paragraph8 : List String := ["ת\"ש", "מה", "בור", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "אף", "כל", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "הוזק", "בו", "חייב"]
def paragraph9 : List String := ["מאי", "לאו", "ממטה", "למעלה", "קא", "חשיב", "והכי", "קאמר", "מטפח", "ועד", "עשרה", "מיתה", "ליכא", "נזקין", "איכא", "אלמא", "לנזקין", "כל", "דהו", "שמע", "מינה", "אין", "אומדין", "לנזקין"]

def words : List String := paragraph8 ++ paragraph9
abbrev pitLiable (depth : Nat) (died : Bool) : Bool := depth ≥ 10 || !died

theorem textualCase  :
    ((words.drop 17).take 14 = ["היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "הוזק", "בו", "חייב"]) ∧
    (pitLiable 9 true = false ∧ pitLiable 9 false = true ∧ pitLiable 10 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 7 = ["מטפח", "ועד", "עשרה", "מיתה", "ליכא", "נזקין", "איכא"]) ∧
    (∀ d, d ≥ 1 → pitLiable d false = true) := by
  refine ⟨by decide, ?_⟩
  intro d _; simp [pitLiable]

end Talmud.PitLessThanTenHandbreadths
