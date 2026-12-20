import VerifiedTalmud.Catalog
/-! 67b:15. Use Rav Ashi’s account. In the nonresidential case compare unrestricted movement throughout the rock with transfers to and from the sea. The permissions switch places at the size boundary. Take crossing in either direction as one class. The stated ranking favors the internal rule. Adding an equal number of instances to both classes preserves that priority. No actual frequencies are given. -/
namespace Talmud.TheRockAndTheMoreFrequentTransfer
open Catalog

def words : List String := ["ומאי", "שנא", "תוכו", "שכיח", "מתוכו", "לים", "ומן", "הים", "לתוכו", "לא", "שכיח:"]
def context67bp11 : List String := ["רב", "אשי", "אמר", "לעולם", "ארישא", "הן", "אמרו", "והן", "אמרו"]
def context67bp13 : List String := ["בית", "סאתים", "דשרי", "לטלטולי", "בכוליה", "אסרי", "רבנן", "לטלטולי", "לא", "מן", "הים", "לתוכו", "ולא", "מתוכו", "לים", "מ\"ט", "רה\"י", "גמורה", "היא"]
def context67bp14 : List String := ["יתר", "מבית", "סאתים", "דאסור", "לטלטולי", "בכוליה", "שרו", "רבנן", "לטלטולי", "מתוכו", "לים", "ומן", "הים", "לתוכו", "מ\"ט", "דלמא", "אמרי", "רה\"י", "גמורה", "היא", "ואתי", "לטלטולי", "בכוליה"]


def useOfRock (large : Bool) := (!large,large)
def priorities (inside crossing : Nat) := inside > crossing

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context67bp11.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem reciprocal (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context67bp13.drop 5).take 10 = ["אסרי", "רבנן", "לטלטולי", "לא", "מן", "הים", "לתוכו", "ולא", "מתוכו", "לים"] ∧
     (context67bp14.drop 6).take 8 = ["שרו", "רבנן", "לטלטולי", "מתוכו", "לים", "ומן", "הים", "לתוכו"] ∧
     (words.drop 0).take 4 = ["ומאי", "שנא", "תוכו", "שכיח"] ∧
     (words.drop 4).take 7 = ["מתוכו", "לים", "ומן", "הים", "לתוכו", "לא", "שכיח:"]) ∧
    ((useOfRock l).1 ≠ (useOfRock l).2 ∧ useOfRock (!l) = ((useOfRock l).2,(useOfRock l).1)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem frequency (i c n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (context67bp14.drop 6).take 8 = ["שרו", "רבנן", "לטלטולי", "מתוכו", "לים", "ומן", "הים", "לתוכו"] ∧
     (words.drop 2).take 9 = ["תוכו", "שכיח", "מתוכו", "לים", "ומן", "הים", "לתוכו", "לא", "שכיח:"]) ∧
    ((priorities (i+n) (c+n) ↔ priorities i c) ∧ (priorities i c → ¬priorities c i)) := by
  refine ⟨by decide, ?_⟩
  unfold priorities
  omega

end Talmud.TheRockAndTheMoreFrequentTransfer
