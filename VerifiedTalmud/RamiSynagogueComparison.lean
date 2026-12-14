import VerifiedTalmud.Catalog
/-! 60a:12. Take the two counts in Rami bar Yeḥezkel’s report as disjoint. No absolute number is supplied. For an even total, a tie is excluded. The same bound covers odd totals. -/
namespace Talmud.RamiSynagogueComparison
open Catalog

def words : List String := ["רמי", "בר", "יחזקאל", "אמר", "בבהכ\"נ", "היו", "יושבין", "ושמעו", "קול", "מאחורי", "בהכ\"נ", "כסבורין", "היו", "שבאו", "עליהם", "אויבים", "דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהן", "אויבים"]

def greaterLoss (crowd enemy : Nat) := enemy < crowd

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 0).take 1 = ["רמי"]) else
  false

theorem textualCase (crowd enemy : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["רמי", "בר", "יחזקאל", "אמר"] ∧
     (words.drop 23).take 5 = ["יותר", "ממה", "שהרגו", "בהן", "אויבים"]) ∧
    (greaterLoss crowd enemy ↔ crowd + enemy < 2*crowd) := by
  refine ⟨by decide, ?_⟩
  unfold greaterLoss
  omega

theorem consequence (crowd enemy : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 16).take 7 = ["דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה"]) ∧
    (greaterLoss crowd enemy ↔ enemy < (crowd + enemy + 1) / 2) := by
  refine ⟨by decide, ?_⟩
  unfold greaterLoss
  omega

end Talmud.RamiSynagogueComparison
