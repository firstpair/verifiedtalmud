import VerifiedTalmud.Catalog
/-! 5a:1–2. The comparison carries the same overnight requirement from Passover to Sukkot. Count successive mornings, with the day of arrival indexed by a. The comparison only expresses remaining until at least the next morning. -/
namespace Talmud.OvernightStayAndTheMorningDeparture
open Catalog

def paragraph1 : List String := ["מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"]
def paragraph2 : List String := ["והתם", "מנלן", "דכתיב", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך"]

def words : List String := paragraph1 ++ paragraph2
abbrev stays124 (arrival departure : Nat) := arrival < departure

theorem textualCase  :
    ((words.drop 0).take 10 = ["מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"]) ∧
    ((paragraph1.drop 3).take 2 = paragraph1.drop 8 ∧ paragraph1.drop 8 = ["טעון","לינה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a d : Nat) :
    ((words.drop 16).take 4 = ["ופנית", "בבקר", "והלכת", "לאהליך"]) ∧
    (stays124 a d ↔ a+1 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold stays124
  omega

end Talmud.OvernightStayAndTheMorningDeparture
