import VerifiedTalmud.Catalog
/-! 39b:6–7. The flags indicate whether ripening and picking fall in the seventh year. Gamliel and Eliezer agree for this purpose. Contrast the tree test here with a hypothetical picking test without deciding the separate tithing dispute. -/
namespace Talmud.EtrogRipeningAcrossTheSeventhYear
open Catalog

def paragraph6 : List String := ["והא", "בין", "ר\"ג", "ובין", "ר'", "אליעזר", "לענין", "שביעית", "אתרוג", "בתר", "חנטה", "אזלינן", "דתנן", "אתרוג", "שוה", "לאילן", "בג'", "דרכים", "ולירק", "בדרך", "אחד"]
def paragraph7 : List String := ["שוה", "לאילן", "בג'", "דרכים", "לערלה", "ולרבעי", "ולשביעית", "ולירק", "בדרך", "אחד"]

def words : List String := paragraph6 ++ paragraph7
abbrev seventhStatus (ripened _picked : Bool) := ripened

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 1 = ["ר\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 11 = ["בין", "ר\"ג", "ובין", "ר'", "אליעזר", "לענין", "שביעית", "אתרוג", "בתר", "חנטה", "אזלינן"]) ∧
    (seventhStatus r true = seventhStatus r false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 10 = ["שוה", "לאילן", "בג'", "דרכים", "לערלה", "ולרבעי", "ולשביעית", "ולירק", "בדרך", "אחד"]) ∧
    (seventhStatus r p ≠ p ↔ r ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.EtrogRipeningAcrossTheSeventhYear
