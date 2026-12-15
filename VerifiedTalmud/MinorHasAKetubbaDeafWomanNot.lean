import VerifiedTalmud.Catalog
/-! 113a:6–7. Wives are 0 a minor, 1 a deaf-mute; the flag marks a husband who chose to keep her. The mishna says a minor has a marriage contract; a deaf-mute does not by enactment. Where the husband chose to keep her, the marriage carries a contract whatever her status. -/
namespace Talmud.MinorHasAKetubbaDeafWomanNot
open Catalog

def paragraph6 : List String := ["וקטנה", "מנלן", "דאית", "לה", "כתובה", "דתנן", "הממאנת", "והשנייה", "ואיילונית", "אין", "להן", "כתובה", "אבל", "יוצאה", "בגט", "וקטנה", "יש", "לה", "כתובה"]
def paragraph7 : List String := ["וחרשת", "מנלן", "דלית", "לה", "כתובה", "דתניא", "חרש", "ושוטה", "שנשאו", "פקחות", "אע\"פ", "שנתפקח", "החרש", "ונשתפה", "השוטה", "אין", "להם", "עליהם", "כלום", "רצו", "לקיימן", "יש", "להם", "כתובה"]

def words : List String := paragraph6 ++ paragraph7
abbrev hasKetubba (wife : Nat) (keptByChoice : Bool) : Bool := wife == 0 || keptByChoice

theorem textualCase  :
    ((words.drop 15).take 4 = ["וקטנה", "יש", "לה", "כתובה"]) ∧
    (hasKetubba 0 false = true ∧ hasKetubba 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    ((words.drop 38).take 5 = ["רצו", "לקיימן", "יש", "להם", "כתובה"]) ∧
    (hasKetubba w true = true) := by
  refine ⟨by decide, ?_⟩
  simp [hasKetubba]

end Talmud.MinorHasAKetubbaDeafWomanNot
