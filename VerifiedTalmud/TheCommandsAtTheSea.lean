import VerifiedTalmud.Catalog
/-! 37a:5. Distinguish Moses as messenger from the people commanded to advance. Limit the three tasks to those following the introductory command to speak. -/
namespace Talmud.TheCommandsAtTheSea
open Catalog

def words : List String := ["באותה", "שעה", "היה", "משה", "מאריך", "בתפלה", "אמר", "לו", "הקב\"ה", "ידידיי", "טובעים", "בים", "ואתה", "מאריך", "בתפלה", "לפני", "אמר", "לפניו", "רבונו", "של", "עולם", "ומה", "בידי", "לעשות", "אמר", "לו", "(שמות", "יד,", "טו)", "דבר", "אל", "בני", "ישראל", "ויסעו", "ואתה", "הרם", "את", "מטך", "ונטה", "את", "ידך", "וגו'"]

inductive Task where | advance | raiseStaff | extendHand deriving DecidableEq
inductive Actor where | israel | moses deriving DecidableEq
abbrev assigned : Task → Actor | .advance => .israel | _ => .moses

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 1 = ["משה"]) else
  false

theorem textualCase (t : Task) :
    (inPassage «moses» = true ∧
     (words.drop 29).take 5 = ["דבר", "אל", "בני", "ישראל", "ויסעו"] ∧
     (words.drop 34).take 4 = ["ואתה", "הרם", "את", "מטך"]) ∧
    (assigned t = .israel ↔ t = .advance) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Task) :
    (inPassage «moses» = true ∧
     (words.drop 34).take 7 = ["ואתה", "הרם", "את", "מטך", "ונטה", "את", "ידך"]) ∧
    (assigned t = .moses ↔ t = .raiseStaff ∨ t = .extendHand) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheCommandsAtTheSea
