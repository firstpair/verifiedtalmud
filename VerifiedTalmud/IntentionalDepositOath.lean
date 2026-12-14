import VerifiedTalmud.Catalog
/-! 37a:4–5. The first flag marks intent and the second the view cited by an abbreviation as Rabbi Shimon’s. Rava bar Itai, who says so, has no catalog entry. Values are in dankas, a sixth of a dinar. Two sela are taken as eight dinars, forty-eight dankas. -/
namespace Talmud.IntentionalDepositOath
open Catalog

def paragraph4 : List String := ["אמר", "להו", "רבא", "בר", "איתי", "מאן", "תנא", "זדון", "שבועת", "הפקדון", "לא", "ניתן", "לכפרה", "ר\"ש", "אבל", "לרבנן", "קרבן", "נמי", "מייתי"]
def paragraph5 : List String := ["אמר", "להו", "רב", "כהנא", "בר", "מינה", "דההיא", "דאנא", "תנינא", "לה", "והכי", "תנינא", "לה", "אחד", "זדונה", "ואחד", "שגגתה", "אשם", "בכסף", "שקלים", "ומאי", "חומרא", "דאילו", "התם", "חטאת", "בת", "דנקא", "והכא", "אשם", "בכסף", "שקלים"]

def words : List String := paragraph4 ++ paragraph5
abbrev bringsOffering (intentional shimonView : Bool) := !(intentional && shimonView)

theorem textualCase (v : Bool) :
    ((words.drop 7).take 6 = ["זדון", "שבועת", "הפקדון", "לא", "ניתן", "לכפרה"]) ∧
    (bringsOffering true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (sin guilt : Nat) :
    ((words.drop 39).take 10 = ["ומאי", "חומרא", "דאילו", "התם", "חטאת", "בת", "דנקא", "והכא", "אשם", "בכסף"]) ∧
    (sin = 1 → guilt = 48 → sin < guilt) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IntentionalDepositOath
