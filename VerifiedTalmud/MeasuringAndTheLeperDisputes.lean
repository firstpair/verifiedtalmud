import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88a:9–10. Code 1 for the navel and 2 for the nose. Code 3 for the neck in the third view. View 0 is the first opinion, view 1 Rabbi Eliezer’s (the oil is put on the place) and view 2 Rabbi Shimon’s (on the left). -/
namespace Talmud.MeasuringAndTheLeperDisputes
open Catalog

def paragraph9 : List String := ["עריפת", "עגלה", "בפלוגתא", "דרבי", "אליעזר", "ורבי", "עקיבא", "דתנן", "מאין", "היו", "מודדין", "רבי", "אליעזר", "אומר", "מטיבורו", "ר'", "עקיבא", "אומר", "מחוטמו", "ר'", "אליעזר", "בן", "יעקב", "אומר", "ממקום", "שנעשה", "חלל", "מצוארו"]
def paragraph10 : List String := ["טהרת", "מצורע", "בפלוגתא", "דר'", "שמעון", "ורבנן", "דתנן", "אין", "לו", "בהן", "יד", "בהן", "רגל", "אוזן", "ימנית", "אין", "לו", "טהרה", "עולמית", "ר'", "אליעזר", "אומר", "נותן", "לו", "על", "מקומו", "ויוצא", "רבי", "שמעון", "אומר", "נותן", "על", "של", "שמאל", "ויוצא"]

def words : List String := paragraph9 ++ paragraph10
abbrev measuredFrom (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 1 else if p = «rabbi-akiva» then 2 else if p = «eliezer-ben-yaakov-sanhedrin-88a» then 3 else 0
abbrev purified (view : Nat) (hasRightThumb : Bool) := hasRightThumb || view != 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["דרבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["ורבי", "עקיבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 55).take 3 = ["רבי", "שמעון", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-sanhedrin-88a» then decide ((paragraph9.drop 19).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase  :
    (participant «eliezer-ben-yaakov-sanhedrin-88a» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["רבי", "אליעזר", "אומר", "מטיבורו"] ∧
     (words.drop 16).take 3 = ["עקיבא", "אומר", "מחוטמו"]) ∧
    (measuredFrom «rabbi-eliezer-b-hyrcanus» = 1 ∧ measuredFrom «eliezer-ben-yaakov-sanhedrin-88a» = 3 ∧ (paragraph9.drop 27) = ["מצוארו"] ∧ measuredFrom «rabbi-akiva» = 2 ∧ measuredFrom «rabbi-eliezer-b-hyrcanus» ≠ measuredFrom «rabbi-akiva»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «eliezer-ben-yaakov-sanhedrin-88a» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 4 = ["אין", "לו", "טהרה", "עולמית"] ∧
     (words.drop 50).take 5 = ["נותן", "לו", "על", "מקומו", "ויוצא"] ∧
     (words.drop 58).take 5 = ["נותן", "על", "של", "שמאל", "ויוצא"]) ∧
    (purified 0 false = false ∧ purified 1 false = true ∧ purified 2 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuringAndTheLeperDisputes
