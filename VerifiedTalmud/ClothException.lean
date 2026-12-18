import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ClothException
open Catalog
set_option autoImplicit false

def barrier (p : Person) (v s : Prop) (w h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (v ∨ s ∨ (3≤w ∧ 3≤h))

def attribution9 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "אמר", "ר'", "יהודה", "בריה", "דרבי", "חייא", "לא", "שנו", "אלא", "גמי", "אבל", "צילצול", "קטן", "חוצץ", "ורבי", "יוחנן", "אמר", "לא", "אמרו", "חציצה", "בפחות", "משלש", "על", "שלש", "אלא", "במקום", "בגדים", "אבל", "שלא", "במקום", "בגדים", "שלש", "על", "שלש", "חוצצות", "פחות", "מיכן", "אינה", "חוצצת", "והיינו", "דרבא", "אמר", "רב", "חסדא"]

def participant (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((attribution9.drop 4).take 6 = ["אמר", "ר'", "יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «rav-chisda» then decide ((attribution9.drop 45).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rava» then decide ((attribution9.drop 43).take 2 = ["והיינו", "דרבא"]) else
  false

theorem smaller (v s : Prop) (w h : Nat) (a : w<3 ∨ h<3) : (participant «yehudah-b-hiyya» = true ∧
     participant «rav-chisda» = true ∧
     participant «rava» = true) ∧
    ((barrier «rabbi-yochanan-b-napacha» v s w h ∧ ¬v) ↔ s ∧ ¬v) := by
  refine ⟨by decide, ?_⟩
  unfold barrier at *
  grind

theorem relocation (s : Prop) (w h : Nat) : (participant «yehudah-b-hiyya» = true ∧
     participant «rav-chisda» = true ∧
     participant «rava» = true) ∧
    ((barrier «rabbi-yochanan-b-napacha» True s w h ∧ ¬barrier «rabbi-yochanan-b-napacha» False s w h) ↔ ¬s ∧ (w<3 ∨ h<3)) := by
  refine ⟨by decide, ?_⟩
  unfold barrier at *
  grind

end Talmud.ClothException
