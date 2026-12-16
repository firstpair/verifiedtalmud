import VerifiedTalmud.Catalog
/-! 10b:8–9. Restrict the comparison to descendants and apply the repeated qualification about doing the deeds of Esau. Model the rejected blanket reading by descent alone. The passage does not decide the standing of unrelated people. -/
namespace Talmud.TheHouseOfEsauAndTheConductQualification
open Catalog

def paragraph8 : List String := ["א\"ל", "אתינא", "לעלמא", "דאתי", "א\"ל", "אין", "א\"ל", "והכתיב", "(עובדיה", "א,", "יח)", "לא", "יהיה", "שריד", "לבית", "עשו", "בעושה", "מעשה", "עשו"]
def paragraph9 : List String := ["תניא", "נמי", "הכי", "לא", "יהיה", "שריד", "לבית", "עשו", "יכול", "לכל", "ת\"ל", "לבית", "עשו", "בעושה", "מעשה", "עשו"]

def words : List String := paragraph8 ++ paragraph9
abbrev included105 (descendant acts : Bool) := descendant && acts

def inPassage (p : Person) : Bool :=
  if p = «obadiah» then decide ((words.drop 8).take 1 = ["(עובדיה"]) else
  if p = «esau» then decide ((words.drop 15).take 1 = ["עשו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «obadiah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 11).take 8 = ["לא", "יהיה", "שריד", "לבית", "עשו", "בעושה", "מעשה", "עשו"] ∧
     (words.drop 27).take 8 = ["יכול", "לכל", "ת\"ל", "לבית", "עשו", "בעושה", "מעשה", "עשו"]) ∧
    (included105 true a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d a : Bool) :
    (inPassage «obadiah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 27).take 2 = ["יכול", "לכל"] ∧
     (words.drop 32).take 3 = ["בעושה", "מעשה", "עשו"]) ∧
    (d ≠ included105 d a ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.TheHouseOfEsauAndTheConductQualification
