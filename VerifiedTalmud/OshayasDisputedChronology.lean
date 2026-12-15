import VerifiedTalmud.Catalog
/-! 9b:1–4. Compare the younger brother’s birth with the older brother’s levirate marriage. Assume distinct times. Treat Rabbi Oshaya’s report as a rejected alternative. It would add disagreement in the birth-first case. -/
namespace Talmud.OshayasDisputedChronology
open Catalog

def paragraph1 : List String := ["דפליגי", "ר\"ש", "ורבנן", "וקתני", "בנולד"]
def paragraph2 : List String := ["ולבסוף", "ייבם", "לא", "פליג", "ר\"ש"]
def paragraph3 : List String := ["והאמר", "ר'", "אושעיא", "חלוק", "היה", "ר\"ש", "אף", "בראשונה"]
def paragraph4 : List String := ["הא", "איתותב", "ר'", "אושעיא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev contested (broader : Bool) (birth marriage : Nat) := broader = true ∨ marriage < birth

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 11).take 2 = ["ר'", "אושעיא"]) else
  false

theorem textualCase (b m : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 4).take 1 = ["בנולד"] ∧
     (words.drop 5).take 5 = ["ולבסוף", "ייבם", "לא", "פליג", "ר\"ש"]) ∧
    (b ≠ m → (¬ contested false b m ↔ b < m)) := by
  refine ⟨by decide, ?_⟩
  simp [contested] <;> omega

theorem consequence (b m : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 5 = ["חלוק", "היה", "ר\"ש", "אף", "בראשונה"] ∧
     (words.drop 18).take 4 = ["הא", "איתותב", "ר'", "אושעיא"]) ∧
    (b ≠ m → ((contested true b m ∧ ¬ contested false b m) ↔ b < m)) := by
  refine ⟨by decide, ?_⟩
  simp [contested] <;> omega

end Talmud.OshayasDisputedChronology
