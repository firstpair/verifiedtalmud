import VerifiedTalmud.Catalog
/-! 72a:14–16. Courtyard, roof, enclosure, another enclosure and the spring are five places, so four passes. The first flag marks that the fats may be burned all night, the second eagerness for the mitzva. Though it was valid all night, they burned it at once. -/
namespace Talmud.MitzvaInItsTime
open Catalog

def paragraph14 : List String := ["ורבי", "לאו", "תלמידיה", "דרבי", "שמעון", "הוא"]
def paragraph15 : List String := ["והתניא", "אמר", "רבי", "כשהיינו", "למדין", "תורה", "אצל", "רבי", "שמעון", "בתקוע", "היינו", "מעלין", "לו", "שמן", "ואלונטית", "מחצר", "לגג", "ומגג", "לקרפיף", "ומקרפיף", "לקרפיף", "אחר", "עד", "שאנו", "מגיעין", "למעיין", "שאנו", "רוחצין", "בו"]
def paragraph16 : List String := ["סבר", "לה", "כאידך", "דרבי", "שמעון", "דתניא", "אמר", "ר'", "שמעון", "בא", "וראה", "כמה", "חביבה", "מצוה", "בשעתה", "שהרי", "הקטר", "חלבים", "ואברים", "כשרים", "כל", "הלילה", "ולא", "היה", "ממתין", "להן", "עד", "שתחשך"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev legs (places : Nat) : Nat := places - 1
abbrev burnNow (validAllNight eager : Bool) : Bool := eager || !validAllNight

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["ורבי", "לאו"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["דרבי", "שמעון", "הוא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 7 = ["כשהיינו", "למדין", "תורה", "אצל", "רבי", "שמעון", "בתקוע"]) ∧
    (p = 5 → legs p = 4) := by
  refine ⟨by decide, ?_⟩
  unfold legs
  omega

theorem consequence (v e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 4 = ["כמה", "חביבה", "מצוה", "בשעתה"]) ∧
    (burnNow true true = true ∧ (burnNow v e = false ↔ v = true ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

end Talmud.MitzvaInItsTime
