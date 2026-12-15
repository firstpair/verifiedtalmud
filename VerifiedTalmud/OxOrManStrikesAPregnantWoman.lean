import VerifiedTalmud.Catalog
/-! 48b:22–23. The flags mark that the striker is a person (not an ox) and that he struck the woman. A person pays even if he meant to strike another; an ox’s owner is exempt. The court assesses her value before giving birth and after giving birth; the payment is the difference. Rabban Shimon ben Gamliel, who comments next, is the Tanna Rabban Shimon ben Gamliel II of the Mishnah. -/
namespace Talmud.OxOrManStrikesAPregnantWoman
open Catalog

def paragraph22 : List String := ["מתני׳", "שור", "שהיה", "מתכוין", "לחבירו", "והכה", "את", "האשה", "ויצאו", "ילדיה", "פטור", "מדמי", "ולדות", "ואדם", "שהיה", "מתכוין", "לחבירו", "והכה", "את", "האשה", "ויצאו", "ילדיה", "משלם", "דמי", "ולדות"]
def paragraph23 : List String := ["כיצד", "משלם", "דמי", "ולדות", "שמין", "את", "האשה", "כמה", "היא", "יפה", "עד", "שלא", "ילדה", "וכמה", "היא", "יפה", "משילדה", "אמר", "רבן", "שמעון", "בן", "גמליאל"]

def words : List String := paragraph22 ++ paragraph23
abbrev paysForOffspring (isPerson struckWoman : Bool) : Bool := isPerson && struckWoman
abbrev offspringValue (before after : Nat) : Nat := before - after

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 43).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 12 = ["ואדם", "שהיה", "מתכוין", "לחבירו", "והכה", "את", "האשה", "ויצאו", "ילדיה", "משלם", "דמי", "ולדות"]) ∧
    (paysForOffspring p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (b a : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 29).take 9 = ["שמין", "את", "האשה", "כמה", "היא", "יפה", "עד", "שלא", "ילדה"]) ∧
    (a ≤ b → offspringValue b a + a = b) := by
  refine ⟨by decide, ?_⟩
  unfold offspringValue
  omega

end Talmud.OxOrManStrikesAPregnantWoman
