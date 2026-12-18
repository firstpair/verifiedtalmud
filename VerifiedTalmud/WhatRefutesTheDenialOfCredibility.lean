import VerifiedTalmud.Catalog
import VerifiedTalmud.ReceiptEvidence
/-! 31b:4. Use the baraita in Rava’s objection at 31b:3. An unsigned receipt produced by a custodian can be accepted without attachment to the document. Keep both signatures and authentication absent. The challenge establishes the evidentiary value of custody, while attachment remains an alternative. -/
namespace Talmud.WhatRefutesTheDenialOfCredibility
open Catalog

def words : List String := ["תיובתא", "דרב", "נחמן", "(תיובתא)"]

abbrev custody1328 (third attached : Prop) := Talmud.ReceiptEvidence.accepted «rava» False False third attached

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["תיובתא", "דרב", "נחמן"]) ∧
    (custody1328 True False ∧ ¬ custody1328 False False) := by
  refine ⟨by decide, ?_⟩
  unfold custody1328 Talmud.ReceiptEvidence.accepted
  simp

theorem consequence (t a : Prop) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 1 = ["(תיובתא)"]) ∧
    (custody1328 t a ↔ t ∨ a) := by
  refine ⟨by decide, ?_⟩
  unfold custody1328 Talmud.ReceiptEvidence.accepted
  simp

end Talmud.WhatRefutesTheDenialOfCredibility
