import VerifiedTalmud.Catalog
/-! 90b:11–12. The flag records that they saw it by day. Night is not a time for judgment. Count one hundred dinars to a maneh and four dinars to a sela. These standard rates are an assumption of the model. -/
namespace Talmud.NightWitnessesAndTyrianManeh
open Catalog

def paragraph11 : List String := ["כי", "תניא", "ההיא", "כגון", "שראו", "בלילה", "דלא", "למעבד", "דינא", "נינהו"]
def paragraph12 : List String := ["ואיבעית", "אימא", "הכי", "קאמר", "ליה", "הא", "אנא", "דסבירא", "לי", "כרבי", "יוסי", "הגלילי", "דאמר", "מנה", "צורי", "והא", "סהדי", "דמסהדי", "בך", "זיל", "הב", "ליה", "מנה", "צורי"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayJudge (sawByDay : Bool) := sawByDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 20).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 7 = ["כגון", "שראו", "בלילה", "דלא", "למעבד", "דינא", "נינהו"]) ∧
    (mayJudge d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 29).take 5 = ["זיל", "הב", "ליה", "מנה", "צורי"]) ∧
    (m = 100 → m / 4 = 25) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NightWitnessesAndTyrianManeh
