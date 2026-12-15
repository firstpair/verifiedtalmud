import VerifiedTalmud.Catalog
/-! 31b:16. No; the mishna invalidates an eiruv sent with one who does not accept the principle, and Rav Ḥisda identifies him as a Samaritan; the flags mark acceptance of eiruv and being a Samaritan. Rav Ḥisda; anyone the model marks as identifying him is he. -/
namespace Talmud.RavHisdaOnTheSamaritanAgent
open Catalog

def words : List String := ["או", "ביד", "מי", "שאינו", "מודה", "בעירוב:", "מאן", "אמר", "רב", "חסדא", "כותאי:"]

abbrev validAgent (acceptsEruv samaritan : Bool) : Bool := acceptsEruv && !samaritan
abbrev identified (p : Person) : Bool := decide (p = «rav-chisda»)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["או", "ביד", "מי", "שאינו", "מודה"]) ∧
    (validAgent false s = false ∧ validAgent true false = true ∧ validAgent a true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 4 = ["מאן", "אמר", "רב", "חסדא"]) ∧
    (∀ p : Person, identified p = true → p = «rav-chisda») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavHisdaOnTheSamaritanAgent
