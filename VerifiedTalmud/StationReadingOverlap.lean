import VerifiedTalmud.Catalog
/-! 26a:7. Index the seven successive readings beginning at one. Each day in the six-day schedule pairs its own reading with the next. With that same consecutive pairing, days separated by at least two places cannot share a reading. -/
namespace Talmud.StationReadingOverlap
open Catalog

def words : List String := ["ביום", "הראשון", "בראשית", "ויהי", "רקיע", "בשני", "יהי", "רקיע", "ויקוו", "המים", "בשלישי", "יקוו", "המים", "ויהי", "מאורות", "ברביעי", "יהי", "מאורות", "וישרצו", "המים", "בחמישי", "ישרצו", "המים", "ותוצא", "הארץ", "בששי", "ותוצא", "הארץ", "ויכלו", "השמים"]

def passages (day : Nat) := [day, day+1]

theorem textualCase (d x : Nat) :
    ((words.drop 0).take 10 = ["ביום", "הראשון", "בראשית", "ויהי", "רקיע", "בשני", "יהי", "רקיע", "ויקוו", "המים"] ∧
     (words.drop 25).take 5 = ["בששי", "ותוצא", "הארץ", "ויכלו", "השמים"]) ∧
    (1 ≤ d → d < 6 → (x ∈ passages d ∧ x ∈ passages (d+1) ↔ x = d+1)) := by
  refine ⟨by decide, ?_⟩
  simp [passages] <;> omega

theorem consequence (a b x : Nat) :
    ((words.drop 10).take 10 = ["בשלישי", "יקוו", "המים", "ויהי", "מאורות", "ברביעי", "יהי", "מאורות", "וישרצו", "המים"]) ∧
    (a+2 ≤ b → b ≤ 6 → x ∈ passages a → x ∉ passages b) := by
  refine ⟨by decide, ?_⟩
  simp [passages] <;> omega

end Talmud.StationReadingOverlap
