import VerifiedTalmud.Catalog
/-! 13b:8–9. Assume an enforceable note and distinguish encumbered property from the debtor’s free assets. Both Meir and the Sages are cited for concern about collusion. Test the two issues independently. -/
namespace Talmud.UnsecuredNoteAndCollusion
open Catalog

def paragraph8 : List String := ["וברייתא", "קתני", "שטר", "שאין", "בו", "אחריות", "נכסים", "ממשעבדי", "הוא", "דלא", "גבי", "הא", "מבני", "חורין", "מגבא", "גבי", "וקתני", "בין", "לר\"מ", "בין", "לרבנן", "חיישינן", "לקנוניא", "דקתני", "אע\"פ", "ששניהם", "מודים", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה", "אלמא", "חיישינן", "לקנוניא"]
def paragraph9 : List String := ["והא", "הני", "תרתי", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev collectible (encumbered : Bool) := !encumbered
abbrev returnByConsent (consent concern : Bool) := consent && !concern

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 14 = ["שטר", "שאין", "בו", "אחריות", "נכסים", "ממשעבדי", "הוא", "דלא", "גבי", "הא", "מבני", "חורין", "מגבא", "גבי"]) ∧
    (collectible e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 6 = ["בין", "לר\"מ", "בין", "לרבנן", "חיישינן", "לקנוניא"] ∧
     (words.drop 24).take 9 = ["אע\"פ", "ששניהם", "מודים", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"] ∧
     (words.drop 36).take 4 = ["והא", "הני", "תרתי", "הוא"]) ∧
    (collectible false = true ∧ returnByConsent true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnsecuredNoteAndCollusion
