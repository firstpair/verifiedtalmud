import VerifiedTalmud.Catalog
/-! 26a:19–21. Track vessel use at removal, sanctification, and the combined final service. Keep sanctification in a vessel under both positions and vary only the final requirement. -/
namespace Talmud.ServiceVesselAtSuccessiveStages
open Catalog

def paragraph19 : List String := ["אימא", "ממתן", "כלי", "ואילך"]
def paragraph20 : List String := ["תא", "שמע", "וחכמים", "אומרים", "קומץ", "טעון", "כלי", "שרת", "כיצד", "קומצו", "מכלי", "שרת", "ומקדשו", "בכלי", "שרת", "ומעלו", "ומקטירו", "בכלי", "שרת", "ר'", "שמעון", "אומר", "כיון", "שקמצו", "מכלי", "שרת", "מעלו", "ומקטירו", "שלא", "בכלי", "שרת", "ודיו"]
def paragraph21 : List String := ["אימא", "כיון", "שקמצו", "וקדשו", "בכלי", "שרת", "מעלו", "ומקטירו", "ודיו"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev vesselStages (taken sanctified brought requireLast : Bool) := taken && sanctified && (brought || !requireLast)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["שמעון"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 10 = ["קומצו", "מכלי", "שרת", "ומקדשו", "בכלי", "שרת", "ומעלו", "ומקטירו", "בכלי", "שרת"]) ∧
    (vesselStages t s true true = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 6 = ["מעלו", "ומקטירו", "שלא", "בכלי", "שרת", "ודיו"] ∧
     (words.drop 36).take 6 = ["אימא", "כיון", "שקמצו", "וקדשו", "בכלי", "שרת"]) ∧
    (vesselStages true s b false ≠ vesselStages true s b true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ServiceVesselAtSuccessiveStages
