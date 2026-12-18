import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 79b:15–16. Test the before-and-after condition in the transmitted statement. The identification of its subject remains under discussion. Exclude simultaneous events. -/
namespace Talmud.ThanksBreadTiming
open Catalog

def words : List String := ["שלח", "רב", "חנינא", "משמיה", "דרבי", "יוחנן", "לא", "שנו", "אלא", "לאחר", "כפרה", "אבל", "לפני", "כפרה", "טעונין", "לחם"]

def bread (p : Person) (offered atonement : Nat) := p = «rabbi-yochanan-b-napacha» ∧ offered < atonement
def senderAndQuestioner : List Person := [«rav-hanina-thanks-offering», «rav-amram»]

theorem later (o a d : Nat) : (senderAndQuestioner = [«rav-hanina-thanks-offering», «rav-amram»] ∧ senderAndQuestioner.Nodup) ∧
    ((bread «rabbi-yochanan-b-napacha» o a ∧ ¬ bread «rabbi-yochanan-b-napacha» (o+d) a ∧ o+d ≠ a) ↔ o < a ∧ a < o+d) := by
  refine ⟨by decide, ?_⟩
  simp [bread]; omega
theorem distinct (o a : Nat) (h : o ≠ a) :
    bread «rabbi-yochanan-b-napacha» o a ↔ ¬ bread «rabbi-yochanan-b-napacha» a o := by simp [bread]; omega
theorem wording : words[9]? = some "לאחר" ∧ words[12]? = some "לפני" ∧
    bread «rabbi-yochanan-b-napacha» 1 2 ∧ ¬ bread «rabbi-yochanan-b-napacha» 2 1 := by simp [words,bread]

end Talmud.ThanksBreadTiming
