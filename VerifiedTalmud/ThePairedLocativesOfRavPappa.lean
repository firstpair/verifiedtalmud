import VerifiedTalmud.Catalog
/-! 70b:1. Read the passage as a lexical clarification by Rav Pappa. Each lemma is repeated and the same two-word complement completes both glosses. Match the opposite locatives in their original order. This checks the wording of the historical text only. -/
namespace Talmud.ThePairedLocativesOfRavPappa
open Catalog

def words : List String := ["למטה", "למטה", "מן", "הביצים", "למעלה", "למעלה", "מן", "הביצים"]

def context70ap26 : List String := ["תנא", "כשם", "שקשה", "למטה", "כפלים", "כך", "יפה", "למעלה", "כפלים", "אמר", "רב", "פפא"]
def clause (n : Nat) := (words.drop (4*n)).take 4
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context70ap26.drop 9).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["למטה", "למטה", "מן", "הביצים"] ∧
     (words.drop 4).take 4 = ["למעלה", "למעלה", "מן", "הביצים"]) ∧
    (words = clause 0 ++ clause 1 ∧ (clause 0).take 2 = ["למטה", "למטה"] ∧ (clause 1).take 2 = ["למעלה", "למעלה"] ∧ (clause 0).drop 2 = (clause 1).drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 1 = ["למטה"] ∧
     (words.drop 4).take 1 = ["למעלה"]) ∧
    (((context70ap26.drop 1).take 8 = ["כשם", "שקשה", "למטה", "כפלים", "כך", "יפה", "למעלה", "כפלים"]) ∧ ((clause 0).head? = context70ap26[3]? ∧ (clause 1).head? = context70ap26[7]? ∧ (clause 0).head? ≠ (clause 1).head?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePairedLocativesOfRavPappa
