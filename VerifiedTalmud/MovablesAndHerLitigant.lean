import VerifiedTalmud.Catalog
/-! 81b:12–13. It may follow Rabbi Meir, who holds that movables are bound for the marriage contract. The flags are his view and that the property is movable. The debtor can say to her: you are not my litigant. Without standing her claim fails even if the property is bound. -/
namespace Talmud.MovablesAndHerLitigant
open Catalog

def paragraph12 : List String := ["מאי", "טעמא", "אילימא", "משום", "דהוו", "להו", "מטלטלי", "ומטלטלי", "לכתובה", "לא", "משעבדי", "דלמא", "רבי", "מאיר", "היא", "דאמר", "מטלטלי", "משעבדי", "לכתובה"]
def paragraph13 : List String := ["ואלא", "משום", "דאמר", "לה", "את", "לאו", "בעלת", "דברים", "דידי", "את"]

def words : List String := paragraph12 ++ paragraph13
abbrev boundForKetuba (meir movable : Bool) : Bool := !movable || meir
abbrev claimStands (herLitigant bound : Bool) : Bool := herLitigant && bound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 4 = ["רבי", "מאיר", "היא", "דאמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 8 = ["דלמא", "רבי", "מאיר", "היא", "דאמר", "מטלטלי", "משעבדי", "לכתובה"]) ∧
    (boundForKetuba true true = true ∧ boundForKetuba false true = false ∧ boundForKetuba m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 6 = ["את", "לאו", "בעלת", "דברים", "דידי", "את"]) ∧
    (claimStands false b = false ∧ claimStands true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MovablesAndHerLitigant
