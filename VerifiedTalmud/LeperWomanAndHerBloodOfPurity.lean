import VerifiedTalmud.Catalog
/-! 34b:6–7. The first flag marks a male leper, the second a female leper. Both are included for their bodily emissions. Plain Rabbi Yitzḥak is the Amora. The first flag marks a woman leper, the second Beit Hillel’s view. Her blood in the days of purity is impure on their view. -/
namespace Talmud.LeperWomanAndHerBloodOfPurity
open Catalog

def paragraph6 : List String := ["דם", "טהרה", "של", "מצורעת", "ב\"ש", "כו'", "מאי", "טעמא", "דב\"ה", "אמר", "ר'", "יצחק", "לזכר", "לרבות", "מצורע", "למעינותיו", "ולנקבה", "לרבות", "מצורעת", "למעינותיה"]
def paragraph7 : List String := ["מאי", "מעינותיה", "אילימא", "שאר", "מעינותיה", "מזכר", "נפקא", "אלא", "לדמה", "לטמא", "דם", "טהרה", "שלה"]

def words : List String := paragraph6 ++ paragraph7
abbrev included (male female : Bool) : Bool := male || female
abbrev impureBloodOfPurity (leper hillelView : Bool) : Bool := leper && hillelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 16).take 4 = ["ולנקבה", "לרבות", "מצורעת", "למעינותיה"]) ∧
    (included m true = true ∧ included true f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 6 = ["אלא", "לדמה", "לטמא", "דם", "טהרה", "שלה"]) ∧
    (impureBloodOfPurity true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LeperWomanAndHerBloodOfPurity
