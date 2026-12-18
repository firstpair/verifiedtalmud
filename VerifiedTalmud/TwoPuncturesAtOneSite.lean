import VerifiedTalmud.Catalog
/-! Rabbi Abba questions Rav Huna at 9a:11 and raises the objection at 9a:14. Assume the observed peck leaves a mark and both sites would remain visible if separate. The objection continues at 9b:1. With an earlier hole the count can match a fresh puncture alone precisely when their locations coincide. -/
namespace Talmud.TwoPuncturesAtOneSite
open Catalog

def earlier : List String := ["איתיביה", "ראה", "צפור", "המנקר", "בתאנה", "ועכבר", "המנקר", "באבטיחים"]
def later : List String := ["חוששין", "שמא", "במקום", "נקב", "נקב"]

def context9ap11 : List String := ["כדבעא", "מיניה", "רבי", "אבא", "מרב", "הונא", "בא", "זאב", "ונטל", "בני", "מעים", "מהו"]
abbrev asks2131 (p : Person) := p = «rabbi-abba» ∧ (context9ap11.drop 2).take 2 = ["רבי","אבא"]
abbrev sites2131 (prior same : Bool) := if prior && !same then 2 else 1

theorem textualCase (p s : Bool) :
    (asks2131 «rabbi-abba» ∧ earlier.take 4 = ["איתיביה","ראה","צפור","המנקר"]) ∧
    (sites2131 p s = 2 ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (s : Bool) :
    (asks2131 «rabbi-abba» ∧ earlier.drop 4 = ["בתאנה","ועכבר","המנקר","באבטיחים"] ∧ later = ["חוששין","שמא","במקום","נקב","נקב"]) ∧
    (sites2131 true s = sites2131 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoPuncturesAtOneSite
