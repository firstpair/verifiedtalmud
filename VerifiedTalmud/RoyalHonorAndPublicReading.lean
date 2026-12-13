import VerifiedTalmud.Catalog
/-! 25b:7. The account of Amnon and Tamar and the bracketed parallel concerning Absalom have the same pair of permissions. Both operations are allowed. In a comparison where concern for David’s honor could block translation alone, the stated pair of permissions rules out that veto. -/
namespace Talmud.RoyalHonorAndPublicReading
open Catalog

def words : List String := ["מעשה", "אמנון", "ותמר", "נקרא", "ומתרגם", "[מעשה", "אבשלום", "נקרא", "ומתרגם]", "פשיטא", "מהו", "דתימא", "ליחוש", "ליקריה", "דדוד", "קמ\"ל"]

def readAndTranslate (veto : Bool) : Bool × Bool := (true, !veto)

def inPassage (p : Person) : Bool :=
  if p = «amnon» then decide ((words.drop 1).take 1 = ["אמנון"]) else
  if p = «tamar-(absalom)» then decide ((words.drop 2).take 1 = ["ותמר"]) else
  if p = «absalom» then decide ((words.drop 6).take 1 = ["אבשלום"]) else
  if p = «king-david» then decide ((words.drop 14).take 1 = ["דדוד"]) else
  false

theorem textualCase  :
    (inPassage «amnon» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     inPassage «absalom» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 5 = ["מעשה", "אמנון", "ותמר", "נקרא", "ומתרגם"] ∧
     (words.drop 5).take 4 = ["[מעשה", "אבשלום", "נקרא", "ומתרגם]"]) ∧
    (readAndTranslate false = (true, true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (veto : Bool) :
    (inPassage «amnon» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     inPassage «absalom» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 12).take 3 = ["ליחוש", "ליקריה", "דדוד"] ∧
     (words.drop 0).take 5 = ["מעשה", "אמנון", "ותמר", "נקרא", "ומתרגם"]) ∧
    (readAndTranslate veto = (true, true) ↔ veto = false) := by
  refine ⟨by decide, ?_⟩
  cases veto <;> decide

end Talmud.RoyalHonorAndPublicReading
