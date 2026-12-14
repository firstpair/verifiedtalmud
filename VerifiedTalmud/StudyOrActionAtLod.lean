import VerifiedTalmud.Catalog
/-! 40b:8. Code action as one and study as two. The sage who answers that study is greater is cited by abbreviation and is not named. The flag records that study leads to action. -/
namespace Talmud.StudyOrActionAtLod
open Catalog

def words : List String := ["וכבר", "היה", "רבי", "טרפון", "וזקנים", "מסובין", "בעלית", "בית", "נתזה", "בלוד", "נשאלה", "שאילה", "זו", "בפניהם", "תלמוד", "גדול", "או", "מעשה", "גדול", "נענה", "רבי", "טרפון", "ואמר", "מעשה", "גדול", "נענה", "ר\"ע", "ואמר", "תלמוד", "גדול", "נענו", "כולם", "ואמרו", "תלמוד", "גדול", "שהתלמוד", "מביא", "לידי", "מעשה"]

abbrev answer (p : Person) : Nat := if p = «rabbi-tarfon» then 1 else 2
abbrev studyGreater (leadsToAction : Bool) := leadsToAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 19).take 6 = ["נענה", "רבי", "טרפון", "ואמר", "מעשה", "גדול"]) ∧
    (answer «rabbi-tarfon» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 33).take 6 = ["תלמוד", "גדול", "שהתלמוד", "מביא", "לידי", "מעשה"]) ∧
    (studyGreater l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.StudyOrActionAtLod
