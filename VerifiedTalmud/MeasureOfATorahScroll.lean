import VerifiedTalmud.Catalog
/-! 14a:5. Measured in handbreadths: its height should equal its circumference when rolled. On gevil, six handbreadths; on kelaf he did not know. -/
namespace Talmud.MeasureOfATorahScroll
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "עושין", "ספר", "תורה", "לא", "ארכו", "יותר", "על", "הקיפו", "ולא", "הקיפו", "יותר", "על", "ארכו", "שאלו", "את", "רבי", "שיעור", "ס\"ת", "בכמה", "אמר", "להן", "בגויל", "ששה", "בקלף", "בכמה", "איני", "יודע"]

abbrev balanced (height circumference : Nat) : Bool := height == circumference

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 18).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 10 = ["לא", "ארכו", "יותר", "על", "הקיפו", "ולא", "הקיפו", "יותר", "על", "ארכו"]) ∧
    (balanced 6 6 = true ∧ balanced 7 6 = false ∧ balanced 6 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 24).take 2 = ["בגויל", "ששה"]) ∧
    (balanced 6 6 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureOfATorahScroll
