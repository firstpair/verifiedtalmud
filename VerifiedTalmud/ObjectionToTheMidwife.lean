import VerifiedTalmud.Catalog
/-! 73b:12–13. The number counts the witnesses who object. She is not believed once a valid objection is raised; with Rabbi Yoḥanan’s rule that means at least two. There is no objection with fewer than two witnesses, so one objector does not count. -/
namespace Talmud.ObjectionToTheMidwife
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "נאמנת", "חיה", "לומר", "זה", "כהן", "וזה", "לוי", "זה", "נתין", "וזה", "ממזר", "במה", "דברים", "אמורים", "שלא", "קרא", "עליה", "שם", "ערער", "אבל", "קרא", "עליה", "ערער", "אינה", "נאמנת"]
def paragraph13 : List String := ["ערער", "דמאי", "אילימא", "ערער", "חד", "והאמר", "רבי", "יוחנן", "אין", "ערער", "פחות", "משנים", "אלא", "ערער", "תרי"]

def words : List String := paragraph12 ++ paragraph13
abbrev validObjection (witnesses : Nat) : Prop := 2 ≤ witnesses
abbrev midwifeBelieved (witnesses : Nat) : Prop := ¬ validObjection witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["אבל", "קרא", "עליה", "ערער", "אינה", "נאמנת"]) ∧
    (midwifeBelieved w ↔ w ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold midwifeBelieved validObjection
  omega

theorem consequence (w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 4 = ["אין", "ערער", "פחות", "משנים"]) ∧
    (w = 1 → ¬ validObjection w) := by
  refine ⟨by decide, ?_⟩
  unfold validObjection
  omega

end Talmud.ObjectionToTheMidwife
