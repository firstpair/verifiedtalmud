import VerifiedTalmud.Catalog
/-! 131a:7. Taking each flag as the corresponding permission under Rabbi Eliezer, no candidate in the four-item list can illustrate an exception exactly when all four permissions hold. The shofar citation alone can close the remaining possibility precisely when the first three cases have already been ruled out as exceptions. -/
namespace Talmud.EliezerAndTheFourPreparations
open Catalog

def words : List String := ["למעוטי", "מאי", "אילימא", "למעוטי", "לולב", "והתניא", "לולב", "וכל", "מכשיריו", "דוחין", "את", "השבת", "דברי", "ר\"א", "ואלא", "למעוטי", "סוכה", "והתניא", "סוכה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "ר\"א", "ואלא", "למעוטי", "מצה", "והתניא", "מצה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "רבי", "אליעזר", "ואלא", "למעוטי", "שופר", "והתניא", "שופר", "וכל", "מכשיריו", "דוחין", "את", "השבת", "דברי", "ר\"א"]

def candidate (lulav sukkah matza shofar : Bool) := !lulav || !sukkah || !matza || !shofar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 37).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (a b c d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 6 = ["לולב", "וכל", "מכשיריו", "דוחין", "את", "השבת"] ∧
     (words.drop 18).take 6 = ["סוכה", "וכל", "מכשיריה", "דוחין", "את", "השבת"] ∧
     (words.drop 30).take 6 = ["מצה", "וכל", "מכשיריה", "דוחין", "את", "השבת"] ∧
     (words.drop 43).take 6 = ["שופר", "וכל", "מכשיריו", "דוחין", "את", "השבת"]) ∧
    (candidate a b c d = false ↔ a = true ∧ b = true ∧ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["למעוטי", "מאי"] ∧
     (words.drop 39).take 3 = ["ואלא", "למעוטי", "שופר"]) ∧
    (candidate a b c true ≠ candidate a b c false ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.EliezerAndTheFourPreparations
