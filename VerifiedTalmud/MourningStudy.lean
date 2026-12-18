import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 103b:1–3. Count day and night as two slots per date. After thirty dates one slot goes to study and the other to eulogy. The year length stays a parameter. -/
namespace Talmud.MourningStudy
open Catalog

def study (teacher : Person) (days : Nat) := if teacher = «rabi» then days - 30 else 0
def eulogies (days : Nat) := 2 * min days 30 + (days - 30)
def attribution1 : List String := ["והושיבו", "ישיבה", "לאחר", "שלשים", "יום", "שמעון", "בני", "חכם", "גמליאל", "בני", "נשיא", "חנינא", "בר", "חמא", "ישב", "בראש:"]
def attribution3 : List String := ["הושיבו", "ישיבה", "לאחר", "שלשים", "יום", "דלא", "עדיפנא", "ממשה", "רבינו", "דכתיב", "(דברים", "לד,", "ח)", "ויבכו", "בני", "ישראל", "את", "משה", "בערבות", "מואב", "שלשים", "יום", "תלתין", "יומין", "ספדין", "ביממא", "וליליא", "מכאן", "ואילך", "ספדו", "ביממא", "וגרסי", "בליליא", "או", "ספדו", "בליליא", "וגרסי", "ביממא", "עד", "דספדי", "תריסר", "ירחי", "שתא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution1.drop 5).take 2 = ["שמעון", "בני"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((attribution1.drop 8).take 2 = ["גמליאל", "בני"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution1.drop 11).take 3 = ["חנינא", "בר", "חמא"]) else
  if p = «moses» then decide ((attribution3.drop 7).take 2 = ["ממשה", "רבינו"]) else
  false

theorem partition (d : Nat) : (participant «rabbi-shimon-b-rabbi» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «moses» = true) ∧
    (study «rabi» d + eulogies d = 2 * d) := by
  refine ⟨by decide, ?_⟩
  simp [study,eulogies]; omega
theorem difference (d : Nat) (h : 30 ≤ d) : (participant «moses» = true) ∧
    (eulogies d = study «rabi» d + 60) := by
  refine ⟨by decide, ?_⟩
  simp [study,eulogies]; omega
theorem resumed (d t : Nat) (h : 30 ≤ d) :
    (participant «moses» = true) ∧
    (study «rabi» (d+t) - study «rabi» d = t ∧ eulogies (d+t) - eulogies d = t) := by
  refine ⟨by decide, ?_⟩
  simp [study,eulogies]; omega

end Talmud.MourningStudy
