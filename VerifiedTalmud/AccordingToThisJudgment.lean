import VerifiedTalmud.Catalog
/-! 33a:13–14. Like the lower verse (the forewarned ox), not the upper (the innocuous ox): an ox that gores a person pays in full. The first flag selects Rabbi Akiva’s reading, the second an innocuous ox. “Shall be done to him” teaches that the payment comes from the ox’s body, not from his superior property, even though the rate is that of a forewarned ox. The first flag marks an innocuous ox, the second payment at the forewarned rate. -/
namespace Talmud.AccordingToThisJudgment
open Catalog

def paragraph13 : List String := ["ר'", "עקיבא", "אומר", "כמשפט", "הזה", "כתחתון", "ולא", "כעליון"]
def paragraph14 : List String := ["יכול", "משלם", "מן", "העלייה", "ת\"ל", "יעשה", "לו", "מגופו", "משלם", "ואינו", "משלם", "מן", "העלייה"]

def words : List String := paragraph13 ++ paragraph14
abbrev fullPayment (akiva innocuous : Bool) : Bool := akiva || !innocuous
abbrev fromSuperior (innocuous forewarnedRate : Bool) : Bool := !innocuous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ר'", "עקיבא", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 5 = ["כמשפט", "הזה", "כתחתון", "ולא", "כעליון"]) ∧
    (fullPayment true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["מגופו", "משלם", "ואינו", "משלם", "מן", "העלייה"]) ∧
    (fromSuperior true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AccordingToThisJudgment
