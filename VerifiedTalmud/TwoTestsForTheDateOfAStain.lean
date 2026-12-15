import VerifiedTalmud.Catalog
/-! 56b:7–8. Use the catalog alias Rabbi Aha. The reference event is the previous laundering. A changed appearance indicates a stain since that wash. Assume the two appearances in the passage. Rabbi associates a crust with the earlier stain and penetration with the later one. -/
namespace Talmud.TwoTestsForTheDateOfAStain
open Catalog

def paragraph7 : List String := ["ר'", "אחא", "אמר", "תחזור", "ותכבסנו", "אם", "נדחה", "מראיתו", "בידוע", "שלאחר", "כבוס", "ואם", "לאו", "בידוע", "שלפני", "הכבוס"]
def paragraph8 : List String := ["רבי", "אומר", "אינו", "דומה", "כתם", "שלאחר", "הכבוס", "לכתם", "שלפני", "הכבוס", "שזה", "מקדיר", "וזה", "מגליד", "ש\"מ", "חזקתו", "בדוק", "ש\"מ"]

def words : List String := paragraph7 ++ paragraph8
abbrev teachers := [«rav-aha»,«rabi»]
inductive Timing where | earlier | later deriving DecidableEq
abbrev wash (changed : Bool) := if changed then Timing.later else Timing.earlier
abbrev inspect (crust : Bool) := if crust then Timing.earlier else Timing.later

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["ר'", "אחא"]) else
  if p = «rabi» then decide ((words.drop 16).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ר'", "אחא", "אמר", "תחזור", "ותכבסנו"] ∧
     (words.drop 5).take 11 = ["אם", "נדחה", "מראיתו", "בידוע", "שלאחר", "כבוס", "ואם", "לאו", "בידוע", "שלפני", "הכבוס"]) ∧
    (teachers.Nodup ∧ wash true = .later ∧ wash false = .earlier) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c k : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 14 = ["רבי", "אומר", "אינו", "דומה", "כתם", "שלאחר", "הכבוס", "לכתם", "שלפני", "הכבוס", "שזה", "מקדיר", "וזה", "מגליד"]) ∧
    (wash c = inspect k ↔ c ≠ k) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

end Talmud.TwoTestsForTheDateOfAStain
