import VerifiedTalmud.Catalog
/-! 41b:1–3. The first flag marks Abaye’s view; the others mark eating it partly roasted and boiled. The baraita counts two for each and three for both. No lashes for a general prohibition: on his view each act incurs only its own set. -/
namespace Talmud.NoLashesForGeneralProhibition
open Catalog

def paragraph1 : List String := ["לוקה", "שתים", "מבושל", "לוקה", "שתים", "נא", "ומבושל", "לוקה", "שלש"]
def paragraph2 : List String := ["אביי", "אמר", "אין", "לוקין", "על", "לאו", "שבכללות"]
def paragraph3 : List String := ["איכא", "דאמרי", "תרתי", "הוא", "דלא", "לקי", "חדא", "מיהת", "לקי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashes (abayeView : Bool) (partlyRoasted boiled : Bool) : Nat := if abayeView then (if partlyRoasted then 1 else 0) + (if boiled then 1 else 0) else (if partlyRoasted then 2 else 0) + (if boiled then 2 else 0) - (if partlyRoasted && boiled then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["נא", "ומבושל", "לוקה", "שלש"]) ∧
    (lashes false true false = 2 ∧ lashes false true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["אין", "לוקין", "על", "לאו", "שבכללות"]) ∧
    (lashes true true false = 1 ∧ lashes true true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoLashesForGeneralProhibition
