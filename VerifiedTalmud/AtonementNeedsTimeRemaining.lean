import VerifiedTalmud.Catalog
/-! 13a:15–16. Rava’s proposed inference about Rabbi Yehuda HaNasi requires a later opportunity for atonement. Treat the available interval as ending at death or sunset, whichever comes first. Before dawn, survival into daylight is essential. The continuation allows immediate death and a violation at the closing boundary. Model the latter as leaving zero available time. With no positive interval either event defeats the premise of automatic later atonement. -/
namespace Talmud.AtonementNeedsTimeRemaining
open Catalog

def paragraph15 : List String := ["אלמה", "לא", "משכחת", "לה", "כגון", "דעבד", "בליליא", "ומית", "דלא", "אתא", "יממא", "לכפורי", "ליה"]
def paragraph16 : List String := ["אלא", "אימא"]

def words : List String := paragraph15 ++ paragraph16
def context13ap14 : List String := ["רבא", "אמר", "הא", "והא", "רבי", "ומודה", "רבי", "בכרת", "דיומא", "דאי", "לא", "תימא", "הכי", "כרת", "דיום", "הכפורים", "לרבי", "לית", "ליה"]
def context13bp1 : List String := ["כרת", "דיממא", "לרבי", "לית", "ליה"]
def context13bp2 : List String := ["אלמה", "לא", "משכחת", "לה", "דאכל", "אומצא", "וחנקיה", "ומית", "אי", "נמי", "דאכל", "סמוך", "לשקיעת", "החמה", "דלא", "הוה", "שהות", "לכפורי", "ליה:"]
def opportunity (act dawn death sunset : Nat) := max act dawn < min death sunset
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context13ap14.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabi» then decide ((context13ap14.drop 5).take 2 = ["ומודה", "רבי"]) else
  false

theorem textualCase (act dawn death sunset : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 8 = ["דעבד", "בליליא", "ומית", "דלא", "אתא", "יממא", "לכפורי", "ליה"]) ∧
    (((context13ap14.drop 13).take 6 = ["כרת", "דיום", "הכפורים", "לרבי", "לית", "ליה"]) ∧ (act < dawn → dawn < sunset → (opportunity act dawn death sunset ↔ dawn < death))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold opportunity
  omega

theorem consequence (act dawn death sunset : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 2 = ["אלא", "אימא"]) ∧
    (((context13bp1.drop 0).take 5 = ["כרת", "דיממא", "לרבי", "לית", "ליה"] ∧ (context13bp2.drop 4).take 4 = ["דאכל", "אומצא", "וחנקיה", "ומית"] ∧ (context13bp2.drop 11).take 8 = ["סמוך", "לשקיעת", "החמה", "דלא", "הוה", "שהות", "לכפורי", "ליה:"]) ∧ (dawn ≤ act → act ≤ death → act ≤ sunset → (¬ opportunity act dawn death sunset ↔ death = act ∨ sunset = act))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold opportunity
  omega

end Talmud.AtonementNeedsTimeRemaining
