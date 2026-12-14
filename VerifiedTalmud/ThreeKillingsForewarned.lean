import VerifiedTalmud.Catalog
/-! 41a:9–12. Each proposed case in the passage has three victims. The Gemara rejects Rav Zevid’s case on this ground. Rav Pappa’s answer is that the ox killed and fled to the marsh each time. -/
namespace Talmud.ThreeKillingsForewarned
open Catalog

def paragraph9 : List String := ["רב", "זביד", "אמר", "כגון", "שהרג", "שלשה", "בהמות"]
def paragraph10 : List String := ["ומועד", "לבהמה", "הוי", "מועד", "לאדם", "אלא", "אמר", "רב", "שימי", "כגון", "שהרג", "שלשה", "עובדי", "כוכבים"]
def paragraph11 : List String := ["ומועד", "לעובדי", "כוכבים", "הוי", "מועד", "לישראל", "אלא", "אמר", "רשב\"ל", "כגון", "שהרג", "שלשה", "בני", "אדם", "טרפה"]
def paragraph12 : List String := ["ומועד", "לטרפה", "הוי", "מועד", "לשלם", "אלא", "אמר", "רב", "פפא", "דקטל", "וערק", "לאגמא", "דקטל", "וערק", "לאגמא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev forewarned (killings : Nat) : Bool := decide (3 ≤ killings)
abbrev carriesOver (sameKind : Bool) := sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 1 = ["זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 44).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["כגון", "שהרג", "שלשה", "בהמות"]) ∧
    (forewarned 3 = true ∧ forewarned 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 5 = ["ומועד", "לבהמה", "הוי", "מועד", "לאדם"]) ∧
    (carriesOver s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeKillingsForewarned
