import VerifiedTalmud.Catalog
/-! 111b:4–6. The names given for caper bush, sorb tree and roof differ in the account of amulets. These are reported traditions. The text gives a lower bound. Every number at least sixty satisfies it, including larger counts. -/
namespace Talmud.TheSorbTreeNearTown
open Catalog

def paragraph4 : List String := ["בי", "פרחי", "רוחי", "דבי", "זרדתא", "שידא", "דבי", "איגרי", "רישפי", "למאי", "נפקא", "מינה", "לקמיעא"]
def paragraph5 : List String := ["דבי", "פרחי", "בריה", "שאין", "לה", "עינים", "למאי", "נפקא", "מינה", "לגזוזי", "לה", "זימנא", "חדא", "הוה", "אזיל", "צורבא", "מרבנן", "לאפנויי", "לבי", "פרחי", "שמע", "דקא", "אתא", "עילויה", "וגזי", "לה", "כי", "אזלא", "חבקיה", "לדיקלא", "צווח", "דיקלא", "ופקעה", "היא"]
def paragraph6 : List String := ["פרחא", "דבי", "זרדתא", "שידי", "הא", "זרדתא", "דסמיכה", "למתא", "לא", "פחתא", "משיתין", "שידי", "למאי", "נפקא", "מינה", "למיכתב", "לה", "קמיעא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev name264 (roof sorb : Bool) := if roof then "rishfei" else if sorb then "shida" else "ruḥei"
abbrev enough264 (number : Nat) := 60 ≤ number

theorem textualCase  :
    ((words.drop 0).take 9 = ["בי", "פרחי", "רוחי", "דבי", "זרדתא", "שידא", "דבי", "איגרי", "רישפי"] ∧
     (words.drop 9).take 4 = ["למאי", "נפקא", "מינה", "לקמיעא"]) ∧
    (name264 false false = "ruḥei" ∧ name264 false true = "shida" ∧ name264 true false = "rishfei") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 51).take 8 = ["הא", "זרדתא", "דסמיכה", "למתא", "לא", "פחתא", "משיתין", "שידי"]) ∧
    (enough264 (60+n) ∧ ¬ enough264 59) := by
  refine ⟨by decide, ?_⟩
  unfold enough264
  omega

end Talmud.TheSorbTreeNearTown
