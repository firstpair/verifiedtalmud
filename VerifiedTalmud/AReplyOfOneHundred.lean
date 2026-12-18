import VerifiedTalmud.Catalog
/-! 99b:1. Rav Dimi answers Abaye in the exchange at 99a:5–9. Compare ordinary volume against multiples of the sacred portion, with the flavor condition fixed. The question at 99a:9 proposes sixty. The reply at 99b:1 instead supplies one hundred. -/
namespace Talmud.AReplyOfOneHundred
open Catalog

def words : List String := ["לא", "במאה"]

def context99ap5 : List String := ["יתיב", "רב", "דימי", "וקאמר", "לה", "להא", "שמעתא"]
def context99ap6 : List String := ["אמר", "ליה", "אביי", "וכל", "איסורין", "שבתורה", "במאה", "והתנן", "למה", "אמרו", "כל", "המחמץ", "ומתבל", "ומדמע", "להחמיר", "מין", "ומינו", "להקל", "ולהחמיר", "מין", "ושאינו", "מינו"]
abbrev enough2001 (rate sacred ordinary : Nat) := rate*sacred ≤ ordinary
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context99ap5.drop 1).take 2 = ["רב", "דימי"]) else
  if p = «abaye» then decide ((context99ap6.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (s n : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["לא", "במאה"]) ∧
    ((enough2001 100 s n ∧ ¬ enough2001 101 s n) ↔ 100*s ≤ n ∧ n-100*s < s) := by
  refine ⟨by decide, ?_⟩
  unfold enough2001
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["לא", "במאה"]) ∧
    ((enough2001 60 1 n ∧ ¬ enough2001 100 1 n) ↔ 60 ≤ n ∧ n ≤ 99) := by
  refine ⟨by decide, ?_⟩
  unfold enough2001
  omega

end Talmud.AReplyOfOneHundred
