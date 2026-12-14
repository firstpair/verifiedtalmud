import VerifiedTalmud.Catalog
/-! 90a:2–4. Views are numbered 0 for Beit Shammai, 1 for Beit Hillel and 2 for Rabbi Akiva. Beit Shammai require a matter of forbidden intercourse; Beit Hillel accept even a burnt dish. For Rabbi Akiva he may divorce her even if he found another woman more attractive, whatever else is the case. -/
namespace Talmud.DivorceForBurntDishOrAnotherWoman
open Catalog

def paragraph2 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "לא", "יגרש", "אדם", "את", "אשתו", "אלא", "אם", "כן", "מצא", "בה", "דבר", "ערוה", "שנאמר", "(דברים", "כד,", "א)", "כי", "מצא", "בה", "ערות", "דבר"]
def paragraph3 : List String := ["ובית", "הלל", "אומרים", "אפילו", "הקדיחה", "תבשילו", "שנאמר", "כי", "מצא", "בה", "ערות", "דבר"]
def paragraph4 : List String := ["ר'", "עקיבא", "אומר", "אפי'", "מצא", "אחרת", "נאה", "הימנה", "שנאמר", "(דברים", "כד,", "א)", "והיה", "אם", "לא", "תמצא", "חן", "בעיניו:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayDivorce (view : Nat) (adultery burntDish foundPrettier : Bool) : Bool := adultery || (view ≥ 1 && burntDish) || (view ≥ 2 && foundPrettier)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 38).take 2 = ["עקיבא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 7 = ["אלא", "אם", "כן", "מצא", "בה", "דבר", "ערוה"]) ∧
    (mayDivorce 0 false true false = false ∧ mayDivorce 0 true false false = true ∧ mayDivorce 1 false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 41).take 4 = ["מצא", "אחרת", "נאה", "הימנה"]) ∧
    (mayDivorce 2 a b true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DivorceForBurntDishOrAnotherWoman
