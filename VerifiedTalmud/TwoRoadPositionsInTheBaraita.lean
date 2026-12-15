import VerifiedTalmud.Catalog
/-! 60b:8. Represent the baraita’s account of the Angel of Death as a textual classification. True for position denotes the middle. Compare the middle and the sides in the two literary settings. -/
namespace Talmud.TwoRoadPositionsInTheBaraita
open Catalog

def words : List String := ["ת\"ר", "דבר", "בעיר", "אל", "יהלך", "אדם", "באמצע", "הדרך", "מפני", "שמלאך", "המות", "מהלך", "באמצע", "הדרכים", "דכיון", "דיהיבא", "ליה", "רשותא", "מסגי", "להדיא", "שלום", "בעיר", "אל", "יהלך", "בצדי", "דרכים", "דכיון", "דלית", "ליה", "רשותא", "מחבי", "חבויי", "ומסגי"]

abbrev cautioned (plague middle : Bool) := plague == middle

theorem textualCase (m : Bool) :
    ((words.drop 1).take 7 = ["דבר", "בעיר", "אל", "יהלך", "אדם", "באמצע", "הדרך"] ∧
     (words.drop 8).take 6 = ["מפני", "שמלאך", "המות", "מהלך", "באמצע", "הדרכים"]) ∧
    (cautioned true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 20).take 6 = ["שלום", "בעיר", "אל", "יהלך", "בצדי", "דרכים"] ∧
     (words.drop 26).take 7 = ["דכיון", "דלית", "ליה", "רשותא", "מחבי", "חבויי", "ומסגי"]) ∧
    (cautioned false m = !cautioned true m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoRoadPositionsInTheBaraita
