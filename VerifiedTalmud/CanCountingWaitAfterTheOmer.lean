import VerifiedTalmud.Catalog
/-! 66a:5. Rabbi Shimon ben Elazar at 66a:4 introduces this discussion. Use calendar days and allow counting on or after the common harvest and offering date as the hypothesis. The reply at 66a:6 supplies the harvest requirement. Distinct hours of the same date are allowed. -/
namespace Talmud.CanCountingWaitAfterTheOmer
open Catalog

def words : List String := ["(ויקרא", "כג,", "טו)", "מיום", "הביאכם", "תספרו", "יכול", "יקצור", "ויביא", "ואימתי", "שירצה", "יספור"]

def context66ap4 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "כתוב", "אחד", "אומר", "(דברים", "טז,", "ח)", "ששת", "ימים", "תאכל", "מצות", "וכתוב", "אחד", "אומר", "(שמות", "יב,", "טו)", "שבעת", "ימים", "מצות", "תאכלו", "הא", "כיצד", "מצה", "שאי", "אתה", "יכול", "לאוכלה", "שבעה", "מן", "החדש", "אתה", "יכול", "לאוכלה", "ששה", "מן", "החדש"]
abbrev delayed2067 (harvest offering count : Nat) := harvest = offering ∧ offering ≤ count
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context66ap4.drop 0).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (h o c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 6 = ["יכול", "יקצור", "ויביא", "ואימתי", "שירצה", "יספור"]) ∧
    (delayed2067 h o c → (c ≠ h ↔ o < c)) := by
  refine ⟨by decide, ?_⟩
  unfold delayed2067
  omega

theorem consequence (h o c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 3).take 3 = ["מיום", "הביאכם", "תספרו"] ∧
     (words.drop 9).take 3 = ["ואימתי", "שירצה", "יספור"]) ∧
    (delayed2067 h o c → (c = h ↔ c - o = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold delayed2067
  omega

end Talmud.CanCountingWaitAfterTheOmer
