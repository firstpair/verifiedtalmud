import VerifiedTalmud.Catalog
/-! 99b:8. Under the cited teaching, holding the adverse outcome fixed, only the expert changes liability with payment. This uses the objection as stated. Within this table the only exemption identifies both expertise and unpaid work. No converse identification follows from liability alone. -/
namespace Talmud.HamaAndThePaidExpert
open Catalog

def words : List String := ["איתיביה", "רב", "חמא", "בר", "גוריא", "לשמואל", "הנותן", "בהמה", "לטבח", "וניבלה", "אומן", "פטור", "הדיוט", "חייב", "ואם", "נותן", "שכר", "בין", "הדיוט", "בין", "אומן", "חייב", "אמר", "ליה", "לעכר", "מוחך"]

def liable (expert paid : Bool) := paid || !expert

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 1).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["לשמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["אומן", "פטור", "הדיוט", "חייב"] ∧
     (words.drop 14).take 8 = ["ואם", "נותן", "שכר", "בין", "הדיוט", "בין", "אומן", "חייב"]) ∧
    (liable e true ≠ liable e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e p : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 4 = ["הנותן", "בהמה", "לטבח", "וניבלה"] ∧
     (words.drop 10).take 2 = ["אומן", "פטור"] ∧
     (words.drop 17).take 5 = ["בין", "הדיוט", "בין", "אומן", "חייב"]) ∧
    (liable e p = false ↔ e = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.HamaAndThePaidExpert
