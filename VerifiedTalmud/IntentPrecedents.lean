import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IntentPrecedents
open Catalog
set_option autoImplicit false

def compatible (p : Person) (i c g a : Prop) := p=«rava» ∧ ((i → g) ∧ (c → a))

def attribution14 : List String := ["מאן", "תנא", "דלא", "בעינן", "כוונה", "לשחיטה", "אמר", "רבא", "ר'", "נתן", "היא", "דתני", "אושעיא", "זעירא", "דמן", "חבריא", "זרק", "סכין", "לנועצה", "בכותל", "והלכה", "ושחטה", "כדרכה", "ר'", "נתן", "מכשיר", "וחכמים", "פוסלים", "הוא", "תני", "לה", "והוא", "אמר", "לה", "הלכה", "כר'", "נתן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution14.drop 34).take 3 = ["הלכה", "כר'", "נתן"]) else
  if p = «oshaya-zeira-of-havraya» then decide ((attribution14.drop 12).take 4 = ["אושעיא", "זעירא", "דמן", "חבריא"]) else
  false

theorem joint (i c : Prop) : (participant «rabbi-natan-habavli» = true ∧
     participant «oshaya-zeira-of-havraya» = true) ∧
    ((compatible «rava» i c True False ∧ compatible «rava» i c False True ↔ ¬i ∧ ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold compatible at *
  grind

theorem oneAlone : (participant «rabbi-natan-habavli» = true ∧
     participant «oshaya-zeira-of-havraya» = true) ∧
    ((compatible «rava» True False True False ∧ ¬compatible «rava» True False False True) ∧ (compatible «rava» False True False True ∧ ¬compatible «rava» False True True False)) := by
  refine ⟨by decide, ?_⟩
  unfold compatible at *
  grind

end Talmud.IntentPrecedents
