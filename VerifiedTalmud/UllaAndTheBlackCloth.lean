import VerifiedTalmud.Catalog
/-! 20a:7. If the small pieces bought after Ulla’s comparison had equal prices, the stated payment of four hundred zuz would force the number of purchases to divide four hundred. Even restricting to multiple purchases at a positive uniform price, the amount paid for the cloth in Ulla’s account admits different counts. No actual count is assigned to the story. -/
namespace Talmud.UllaAndTheBlackCloth
open Catalog

def words : List String := ["עולא", "אמר", "כלבושא", "סיואה", "עולא", "אקלע", "לפומבדיתא", "חזייה", "לההוא", "טייעא", "דלבוש", "לבושא", "אוכמא", "אמר", "להו", "שחור", "דתנן", "כי", "האי", "מרטו", "מיניה", "פורתא", "פורתא", "יהבו", "ביה", "ארבע", "מאה", "זוזי"]

def payments (price people : Nat) := price * people = 400

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  false

theorem textualCase (p n : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 3 = ["עולא", "אקלע", "לפומבדיתא"] ∧
     (words.drop 19).take 9 = ["מרטו", "מיניה", "פורתא", "פורתא", "יהבו", "ביה", "ארבע", "מאה", "זוזי"]) ∧
    (payments p n → n ∣ 400) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨p, by rw [Nat.mul_comm]; exact h.symm⟩

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 15).take 4 = ["שחור", "דתנן", "כי", "האי"] ∧
     (words.drop 23).take 5 = ["יהבו", "ביה", "ארבע", "מאה", "זוזי"]) ∧
    (∃ p n q m, payments p n ∧ payments q m ∧ 0 < p ∧ 0 < q ∧ 1 < n ∧ 1 < m ∧ n ≠ m) := by
  refine ⟨by decide, ?_⟩
  exact ⟨10,40,20,20,by unfold payments; decide⟩

end Talmud.UllaAndTheBlackCloth
