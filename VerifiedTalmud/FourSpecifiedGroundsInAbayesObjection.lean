import VerifiedTalmud.Catalog
/-! 21b:10. Abaye’s citation distinguishes the food, the Festival restriction and two separate mixture offenses. The Hebrew paragraph breaks off during enumeration. The count is five. The unfinished final clause leaves one ground unidentified within this paragraph. -/
namespace Talmud.FourSpecifiedGroundsInAbayesObjection
open Catalog

def words : List String := ["איתיביה", "אביי", "ואין", "חילוק", "מלאכות", "ביום", "טוב", "והתנן", "המבשל", "גיד", "בחלב", "ביו\"ט", "ואכלו", "לוקה", "חמש", "לוקה", "משום", "אוכל", "גיד", "ולוקה", "משום", "מבשל", "ביום", "טוב", "שלא", "לצורך", "ולוקה", "משום", "מבשל", "גיד", "בחלב", "ולוקה", "משום", "אוכל", "בשר", "בחלב", "ולוקה"]

inductive Ground where | eatingNerve | needlessCooking | cookingMixture | eatingMixture deriving DecidableEq
abbrev explicitGrounds := [Ground.eatingNerve,.needlessCooking,.cookingMixture,.eatingMixture]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 4 = ["לוקה", "משום", "אוכל", "גיד"] ∧
     (words.drop 19).take 7 = ["ולוקה", "משום", "מבשל", "ביום", "טוב", "שלא", "לצורך"] ∧
     (words.drop 26).take 5 = ["ולוקה", "משום", "מבשל", "גיד", "בחלב"] ∧
     (words.drop 31).take 5 = ["ולוקה", "משום", "אוכל", "בשר", "בחלב"]) ∧
    (explicitGrounds.Nodup ∧ explicitGrounds.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 2 = ["לוקה", "חמש"]) ∧
    (explicitGrounds.length + n = 5 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [explicitGrounds] <;> omega

end Talmud.FourSpecifiedGroundsInAbayesObjection
