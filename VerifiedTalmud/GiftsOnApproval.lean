import VerifiedTalmud.Catalog
/-! 31b:2. The teaching supporting Shmuel states two amounts for gifts taken on approval. When the benefit is worth less than the price, the extra amount upon acceptance is exactly the difference. Ignoring accidental loss on the outward trip, which the teaching treats separately, the two possible payments coincide precisely when the benefit and the price have equal value. -/
namespace Talmud.GiftsOnApproval
open Catalog

def words : List String := ["תניא", "כוותיה", "דשמואל", "הלוקח", "כלים", "מן", "התגר", "לשגרן", "לבית", "חמיו", "ואמר", "לו", "אם", "מקבלין", "אותן", "ממני", "אני", "נותן", "לך", "דמיהם", "ואם", "לאו", "אני", "נותן", "לך", "לפי", "טובת", "הנאה", "שבהן", "נאנסו", "בהליכה", "חייב"]

def due (accepted : Bool) (price useValue : Nat) := if accepted then price else useValue

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["דשמואל"]) else
  false

theorem textualCase (p v : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 17 = ["אם", "מקבלין", "אותן", "ממני", "אני", "נותן", "לך", "דמיהם", "ואם", "לאו", "אני", "נותן", "לך", "לפי", "טובת", "הנאה", "שבהן"]) ∧
    (v < p → due true p v - due false p v = p-v ∧ due false p v < due true p v) := by
  refine ⟨by decide, ?_⟩
  simp [due]

theorem consequence (p v : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["אני", "נותן", "לך", "דמיהם"] ∧
     (words.drop 25).take 4 = ["לפי", "טובת", "הנאה", "שבהן"] ∧
     (words.drop 29).take 3 = ["נאנסו", "בהליכה", "חייב"]) ∧
    (due true p v = due false p v ↔ p = v) := by
  refine ⟨by decide, ?_⟩
  simp [due]

end Talmud.GiftsOnApproval
