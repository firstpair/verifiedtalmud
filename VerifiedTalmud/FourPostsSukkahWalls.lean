import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4b:13. Widths in handbreadths: if each post, split at a right angle, gives a handbreadth on each side, it counts as a corner piece. Two walls of proper size and a third of even one handbreadth. -/
namespace Talmud.FourPostsSukkahWalls
open Catalog

def words : List String := ["ת\"ר", "נעץ", "ארבעה", "קונדיסין", "בארץ", "וסיכך", "על", "גבן", "ר'", "יעקב", "אומר", "רואין", "כל", "שאילו", "יחקקו", "ויחלקו", "ויש", "בהן", "טפח", "לכאן", "וטפח", "לכאן", "נידונין", "משום", "דיומד", "ואם", "לאו", "אין", "נידונין", "משום", "דיומד", "שהיה", "רבי", "יעקב", "אומר", "דיומדי", "סוכה", "טפח", "וחכמים", "אומרים", "עד", "שיהו", "שתים", "כהלכתן", "ושלישית", "אפילו", "טפח:"]

abbrev diumad (a b : Nat) : Prop := 1 ≤ a ∧ 1 ≤ b
abbrev fitWalls (proper third : Nat) : Prop := 2 ≤ proper ∧ 1 ≤ third


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-sukkah-posts» then decide ((words.drop 8).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-yaakov-sukkah-posts» = true) ∧
    (((words.drop 16).take 6 = ["ויש", "בהן", "טפח", "לכאן", "וטפח", "לכאן"]) ∧
    (1 ≤ a → 1 ≤ b → diumad a b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold diumad
  omega

theorem consequence (p t : Nat) :
    (participant «rabbi-yaakov-sukkah-posts» = true) ∧
    (((words.drop 40).take 6 = ["עד", "שיהו", "שתים", "כהלכתן", "ושלישית", "אפילו"]) ∧
    (p = 2 → t = 1 → fitWalls p t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fitWalls
  omega

end Talmud.FourPostsSukkahWalls
