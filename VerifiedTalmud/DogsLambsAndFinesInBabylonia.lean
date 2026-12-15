import VerifiedTalmud.Catalog
/-! 15b:13–16. First flag: the payment is a fine; second: the injured party has already seized the owner’s property. Half-damage is a fine, and fines are not collected in Babylonia; when the prey was small the act is ordinary eating and is paid in full. If he seized property, the court does not take it back from him even where the payment is a fine. -/
namespace Talmud.DogsLambsAndFinesInBabylonia
open Catalog

def paragraph13 : List String := ["והשתא", "דאמרת", "פלגא", "נזקא", "קנסא", "האי", "כלבא", "דאכל", "אימרי", "ושונרא", "דאכלה", "תרנגולא", "משונה", "הוא", "ולא", "מגבינן", "בבבל"]
def paragraph14 : List String := ["והני", "מילי", "ברברבי", "אבל", "בזוטרי", "אורחיה", "הוא"]
def paragraph15 : List String := ["ואי", "תפס", "לא", "מפקינן", "מיניה"]
def paragraph16 : List String := ["ואי", "אמר", "קבעו", "לי", "זימנא", "דאזלינא", "לארעא", "דישראל", "קבעינן", "ליה", "ואי", "לא", "אזיל", "משמתינן", "ליה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev isFine (largePrey : Bool) : Bool := largePrey
abbrev collected (fine seized : Bool) : Bool := !fine || seized

theorem textualCase (s : Bool) :
    ((words.drop 14).take 3 = ["ולא", "מגבינן", "בבבל"]) ∧
    (collected true false = false ∧ collected (isFine false) s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 24).take 5 = ["ואי", "תפס", "לא", "מפקינן", "מיניה"]) ∧
    (collected true true = true ∧ collected f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DogsLambsAndFinesInBabylonia
