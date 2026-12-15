import VerifiedTalmud.Catalog
/-! 22a:1–2. Compare delivery of the intact plant with detachment. The decree addresses the risk of detachment even if the whole pot can be delivered. Treat pulling the pot and taking possession of the plants as distinct acquisitions under the stated sales. -/
namespace Talmud.PottedLeafAndSeparateAcquisitions
open Catalog

def paragraph1 : List String := ["דשקיל", "ליה", "ויהיב", "ליה", "ניהלה", "רבא", "אמר", "פסול", "גזרה", "שמא", "יקטום:"]
def paragraph2 : List String := ["עציץ", "של", "אחד", "וזרעים", "של", "אחר", "מכר", "בעל", "עציץ", "לבעל", "זרעים", "כיון", "שמשך", "קנה", "מכר", "בעל", "זרעים", "לבעל", "עציץ", "לא", "קנה", "עד", "שיחזיק", "בזרעים"]

def words : List String := paragraph1 ++ paragraph2
abbrev accepted (intact applyDecree : Bool) := intact && !applyDecree
abbrev acquire (pot pull possession : Bool) := if pot then pull else possession

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["דשקיל", "ליה", "ויהיב", "ליה", "ניהלה"] ∧
     (words.drop 5).take 6 = ["רבא", "אמר", "פסול", "גזרה", "שמא", "יקטום:"]) ∧
    (accepted i false ≠ accepted i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 8 = ["מכר", "בעל", "עציץ", "לבעל", "זרעים", "כיון", "שמשך", "קנה"] ∧
     (words.drop 30).take 5 = ["לא", "קנה", "עד", "שיחזיק", "בזרעים"]) ∧
    (acquire true p h ≠ acquire false p h ↔ p ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.PottedLeafAndSeparateAcquisitions
