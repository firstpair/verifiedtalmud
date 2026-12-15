import VerifiedTalmud.Catalog
/-! 17a:21–23. Use ordered event slots. A sale must follow the written date and precede the actual loan. Model only the extra interval of potential collection. A same-date note supplies no such interval. -/
namespace Talmud.TheGainFromAnAntedatedNote
open Catalog

def paragraph21 : List String := ["ואוקימנא", "כשחייב", "מודה", "ומשום", "שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי", "ואתי", "למטרף", "לקוחות", "מניסן", "ועד", "תשרי", "שלא", "כדין"]
def paragraph22 : List String := ["ולא", "אמרינן", "דא\"כ", "מלוה", "גופיה", "לא", "שביק", "דא\"ל", "כתוב", "שטרא", "אחרינא", "בתשרי", "דדלמא", "שמעי", "רבנן", "ומפסדי", "לי"]
def paragraph23 : List String := ["אמרי", "התם", "משום", "דאית", "ליה", "רווחא", "דקא", "טריף", "לקוחות", "מניסן", "ועד", "תשרי", "מינח", "ניחא", "ליה", "ולא", "אמר", "ולא", "מידי", "הכא", "כיון", "דלית", "ליה", "רווחא", "דסוף", "סוף", "שטרא", "האידנא", "כתיב", "מאי", "איכא", "דקטריף", "לקוחות", "בשטר", "שנמחל", "שיעבודו", "לא", "שביק:"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev extraReach (written loan sale : Nat) := written < sale ∧ sale < loan

theorem textualCase (w l : Nat) :
    ((words.drop 4).take 8 = ["שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי"] ∧
     (words.drop 12).take 8 = ["ואתי", "למטרף", "לקוחות", "מניסן", "ועד", "תשרי", "שלא", "כדין"]) ∧
    ((∃ s, extraReach w l s) ↔ w + 1 < l) := by
  refine ⟨by decide, ?_⟩
  unfold extraReach; constructor
  · rintro ⟨s, hs⟩; omega
  · intro h; exact ⟨w+1, by omega, h⟩

theorem consequence (d s : Nat) :
    ((words.drop 38).take 5 = ["התם", "משום", "דאית", "ליה", "רווחא"] ∧
     (words.drop 56).take 10 = ["הכא", "כיון", "דלית", "ליה", "רווחא", "דסוף", "סוף", "שטרא", "האידנא", "כתיב"]) ∧
    (¬ extraReach d d s) := by
  refine ⟨by decide, ?_⟩
  unfold extraReach; omega

end Talmud.TheGainFromAnAntedatedNote
