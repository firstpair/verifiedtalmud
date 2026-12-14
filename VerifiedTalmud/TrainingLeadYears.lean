import VerifiedTalmud.Catalog
/-! 82a:4–5. Measure both in whole years before the age of obligation. Let m be the age of maturity in years, at least two. Rabbi Yoḥanan reads both figures as counted back from it. -/
namespace Talmud.TrainingLeadYears
open Catalog

def paragraph4 : List String := ["תנן", "התינוקות", "אין", "מענין", "אותן", "ביוה\"כ", "אבל", "מחנכין", "אותן", "לפני", "שנה", "ולפני", "שתים", "בשלמא", "לרב", "הונא", "ורב", "נחמן", "לפני", "שנה", "ולפני", "שתים", "לפני", "שנה", "לדבריהן", "ולפני", "שתים", "לדבריהן"]
def paragraph5 : List String := ["אלא", "לרבי", "יוחנן", "קשיא", "אמר", "לך", "רבי", "יוחנן", "מאי", "שנה", "או", "שתים", "סמוך", "לפירקן"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 1 = ["נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["לפני", "שנה", "ולפני", "שתים"]) ∧
    (a = 1 → b = 2 → b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["מאי", "שנה", "או", "שתים", "סמוך", "לפירקן"]) ∧
    (2 ≤ m → m - 2 < m - 1 ∧ (m - 1) + 1 = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TrainingLeadYears
