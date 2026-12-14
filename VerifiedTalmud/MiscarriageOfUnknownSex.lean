import VerifiedTalmud.Catalog
/-! 71a:9–12. The flags mark that the fetus may be male and that it may be female; the result is the days of impurity, seven for a male and fourteen for a female. If male, she observes the days for a male. The flags are as above. She observes both, so the longer impurity of a female applies; this is Rabbi Meir’s view, while the Rabbis say a fetus not of human form is not offspring. -/
namespace Talmud.MiscarriageOfUnknownSex
open Catalog

def paragraph9 : List String := ["בהמה", "טהורה", "בכלל", "חיה", "טהורה", "ליצירה", "דתנן", "המפלת", "מין", "בהמה", "חיה", "ועוף", "בין", "טמאין", "בין", "טהורין", "אם", "זכר", "תשב", "לזכר"]
def paragraph10 : List String := ["אם", "נקבה", "תשב", "לנקבה"]
def paragraph11 : List String := ["אינו", "ידוע", "תשב", "לזכר", "ולנקבה"]
def paragraph12 : List String := ["דברי", "רבי", "מאיר"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev impureDays (maybeMale maybeFemale : Bool) : Nat := if maybeFemale then 14 else if maybeMale then 7 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 4 = ["אם", "זכר", "תשב", "לזכר"]) ∧
    (impureDays true false = 7 ∧ impureDays false true = 14) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 5 = ["אינו", "ידוע", "תשב", "לזכר", "ולנקבה"]) ∧
    (impureDays true true = 14 ∧ impureDays true true = max (impureDays true false) (impureDays false true) ∧ impureDays m true ≥ impureDays m false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MiscarriageOfUnknownSex
