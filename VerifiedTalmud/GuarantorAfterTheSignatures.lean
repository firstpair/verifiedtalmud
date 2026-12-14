import VerifiedTalmud.Catalog
/-! 102a:7–8. The first flag marks Ben Nannas’s view, the second encumbered (sold) property. Rabbi Yishmael lets the creditor collect from free property; Ben Nannas allows neither. Like one who tells a strangler “leave him and I will pay”, the loan was not given on his trust. The first flag marks a loan given on the guarantor’s trust, the second his promise. -/
namespace Talmud.GuarantorAfterTheSignatures
open Catalog

def paragraph7 : List String := ["מעשה", "בא", "לפני", "רבי", "ישמעאל", "ואמר", "גובה", "מנכסים", "בני", "חורין", "אמר", "לו", "בן", "ננס", "אינו", "גובה", "לא", "מנכסים", "בני", "חורין", "ולא", "מנכסים", "משועבדים"]
def paragraph8 : List String := ["אמר", "לו", "למה", "אמר", "לו", "הרי", "שהיה", "חונק", "את", "חבירו", "בשוק", "ומצא", "חבירו", "ואמר", "לו", "הנח", "לו", "ואני", "אתן", "לך", "פטור", "שלא", "על", "אמונתו", "הלוהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev collects (benNannas encumbered : Bool) := !benNannas && !encumbered
abbrev liable (onHisTrust promised : Bool) := onHisTrust && promised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 3 = ["לפני", "רבי", "ישמעאל"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 10).take 4 = ["אמר", "לו", "בן", "ננס"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 14).take 9 = ["אינו", "גובה", "לא", "מנכסים", "בני", "חורין", "ולא", "מנכסים", "משועבדים"]) ∧
    (collects b e = true ↔ b = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 44).take 4 = ["שלא", "על", "אמונתו", "הלוהו"]) ∧
    (liable false p = false ∧ (liable t p = true ↔ t = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.GuarantorAfterTheSignatures
