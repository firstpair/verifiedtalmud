import VerifiedTalmud.Catalog
/-! 52b:14–16. Accepted as good but at its actual value: second tithe is not slighted twice. The flags mark tithe worth less than a peruta and the impossibility of exact coins. Hizkiyah: on the first coins already used, since no one can be exact with his coins. -/
namespace Talmud.ErodedCoinsAndHizkiyyasRule
open Catalog

def paragraph14 : List String := ["מאי", "ביפה", "בתורת", "יפה", "דתרי", "זילי", "לא", "מזלזלינן", "ביה"]
def paragraph15 : List String := ["גופא", "אמר", "חזקיה", "מעשר", "שני", "שאין", "בו", "שוה", "פרוטה", "אומר", "הוא", "וחומשו", "מחולל", "על", "מעות", "הראשונות", "לפי", "שאי", "אפשר", "לו", "לאדם", "לצמצם", "מעותיו"]
def paragraph16 : List String := ["מיתיבי", "התרומה", "והביכורים", "חייבין", "עליהן", "מיתה", "וחומש"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev redeemedOnFirst (lessThanPeruta impreciseCoins : Bool) := lessThanPeruta && impreciseCoins

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 11).take 1 = ["חזקיה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 4).take 5 = ["דתרי", "זילי", "לא", "מזלזלינן", "ביה"]) ∧
    (redeemedOnFirst true true = true ∧ redeemedOnFirst false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 25).take 7 = ["לפי", "שאי", "אפשר", "לו", "לאדם", "לצמצם", "מעותיו"]) ∧
    (redeemedOnFirst l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ErodedCoinsAndHizkiyyasRule
