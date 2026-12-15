import VerifiedTalmud.Catalog
/-! 89a:15–16. The baraita teaches that one who took it did not fulfil his obligation; the flags mark the idolatrous lulav and taking it. Rav Reḥumi, who presses the question in the English, is not named in the Hebrew here. Rav Ashi; anyone the model marks as drawing the distinction is he. -/
namespace Talmud.LulavOfIdolatryAndCoveringTheBlood
open Catalog

def paragraph15 : List String := ["לולב", "של", "עבודת", "כוכבים", "לא", "יטול", "מאי", "לאו", "אם", "נטל", "לא", "יצא", "לא", "אם", "נטל", "יצא", "והתניא", "תקע", "לא", "יצא", "נטל", "לא", "יצא"]
def paragraph16 : List String := ["אמר", "רב", "אשי", "הכי", "השתא", "התם"]

def words : List String := paragraph15 ++ paragraph16
abbrev fulfils (idolatrous taken : Bool) : Bool := taken && !idolatrous
abbrev distinguishes (p : Person) : Bool := decide (p = «rav-ashi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 23).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 3 = ["נטל", "לא", "יצא"]) ∧
    (fulfils true t = false ∧ fulfils false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 23).take 6 = ["אמר", "רב", "אשי", "הכי", "השתא", "התם"]) ∧
    (∀ p : Person, distinguishes p = true → p = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.LulavOfIdolatryAndCoveringTheBlood
