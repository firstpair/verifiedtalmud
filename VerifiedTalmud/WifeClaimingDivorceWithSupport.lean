import VerifiedTalmud.Catalog
/-! 64b:2–3. First flag: she claims before her husband that he divorced her; second: someone else supports her claim. The presumption is that a woman would not be so brazen before her husband. The speaker, Rav Hamnuna, is left unnamed because the catalog has two entries for him that cannot yet be told apart. Where another supports her, she would be brazen, so the presumption gives her no credibility. -/
namespace Talmud.WifeClaimingDivorceWithSupport
open Catalog

def paragraph2 : List String := ["וליהמנה", "לדידה", "מדרב", "המנונא", "דאמר", "רב", "המנונא", "האשה", "שאמרה", "לבעלה", "גירשתני", "נאמנת", "חזקה", "אין", "האשה", "מעיזה", "פניה", "בפני", "בעלה"]
def paragraph3 : List String := ["ה\"מ", "היכא", "דליכא", "דקא", "מסייע", "לה", "אבל", "היכא", "דמסייע", "לה", "מעיזה", "ומעיזה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev believed (claimsDivorce supported : Bool) : Bool := claimsDivorce && !supported

theorem textualCase  :
    ((words.drop 7).take 5 = ["האשה", "שאמרה", "לבעלה", "גירשתני", "נאמנת"]) ∧
    (believed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 25).take 5 = ["אבל", "היכא", "דמסייע", "לה", "מעיזה"]) ∧
    (believed c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WifeClaimingDivorceWithSupport
