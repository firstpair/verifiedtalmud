import VerifiedTalmud.Catalog
/-! 108b:1–4. Assume the intervening remarriages in the Mishnah and consider only the divorce bar for the specified husband. Compare a refusal of the same husband with a refusal of another in the two sequences. -/
namespace Talmud.RefusalAndTheIdentityOfTheHusband
open Catalog

def paragraph1 : List String := ["זה", "הכלל", "גט", "אחר", "מיאון", "אסורה", "לחזור", "לו", "מיאון", "אחר", "גט", "מותרת", "לחזור", "לו"]
def paragraph2 : List String := ["הממאנת", "באיש", "ונשאת", "לאחר", "וגירשה", "לאחר", "ומיאנה", "בו", "לאחר", "וגירשה", "זה", "הכלל", "כל", "שיוצאה", "הימנו", "בגט", "אסורה", "לחזור", "לו", "במיאון", "מותרת", "לחזור", "לו:"]
def paragraph3 : List String := ["גמ׳", "אלמא", "אתי", "מיאון", "ומבטל", "גט", "ורמינהי"]
def paragraph4 : List String := ["הממאנת", "באיש", "ונשאת", "לאחר", "וגירשה", "לאחר", "ומיאנה", "בו", "לאחר", "וגירשה", "זה", "הכלל", "כל", "שיצתה", "הימנו", "בגט", "אסורה", "לחזור", "לו", "במיאון", "מותרת", "לחזור", "לו", "אלמא", "לא", "אתי", "מיאון", "דחבריה", "ובטיל", "גיטא", "דידיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev afterExit (barred sameMan divorce : Bool) := if sameMan then divorce else barred

theorem textualCase (b : Bool) :
    ((words.drop 2).take 12 = ["גט", "אחר", "מיאון", "אסורה", "לחזור", "לו", "מיאון", "אחר", "גט", "מותרת", "לחזור", "לו"]) ∧
    (afterExit (afterExit b true false) true true = true ∧ afterExit (afterExit b true true) true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b same : Bool) :
    ((words.drop 38).take 5 = ["אלמא", "אתי", "מיאון", "ומבטל", "גט"] ∧
     (words.drop 68).take 7 = ["לא", "אתי", "מיאון", "דחבריה", "ובטיל", "גיטא", "דידיה"]) ∧
    (afterExit (afterExit b true true) same false = false ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases same <;> decide

end Talmud.RefusalAndTheIdentityOfTheHusband
