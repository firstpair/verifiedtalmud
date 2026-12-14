import VerifiedTalmud.Catalog
/-! 91a:20–21. Count the remainder from the wafers of Israelites’ meal offerings and the remainder of the leper’s log of oil. Rabbi Shimon of the Mishnah is taken as Rabbi Shimon bar Yoḥai. Rabbi Shimon reasons that oil is not brought as a gift by itself. Rabbi Tarfon says it is, which removes the inference. -/
namespace Talmud.OilSeenInTheCourtyard
open Catalog

def paragraph20 : List String := ["מתני׳", "אמר", "רבי", "שמעון", "אם", "ראית", "שמן", "שהוא", "מתחלק", "בעזרה", "אין", "צריך", "לשאול", "מהו", "אלא", "מותר", "רקיקי", "מנחות", "ישראל", "ולוג", "שמן", "של", "מצורע"]
def paragraph21 : List String := ["אם", "ראית", "שמן", "שהוא", "ניתן", "על", "גבי", "האישים", "אין", "צריך", "לשאול", "מהו", "אלא", "מותר", "רקיקי", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "שאין", "מתנדבין", "שמן", "רבי", "טרפון", "אומר", "מתנדבין", "שמן:"]

def words : List String := paragraph20 ++ paragraph21
abbrev mustBeLeftover (onTheFire oilVolunteered : Bool) := onTheFire && !oilVolunteered

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["אמר", "רבי", "שמעון"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 46).take 3 = ["רבי", "טרפון", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 15).take 8 = ["מותר", "רקיקי", "מנחות", "ישראל", "ולוג", "שמן", "של", "מצורע"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 43).take 7 = ["שאין", "מתנדבין", "שמן", "רבי", "טרפון", "אומר", "מתנדבין"]) ∧
    (mustBeLeftover true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OilSeenInTheCourtyard
