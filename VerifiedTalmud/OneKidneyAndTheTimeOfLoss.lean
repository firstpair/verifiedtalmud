import VerifiedTalmud.Catalog
/-! 39a:21–23. The first resolution distinguishes an original condition from loss of an existing organ. Only loss counts as a deficiency in that proposal. Assume no congenital case. Loss after slaughter but before reception passes the earlier checkpoint alone. Whether this suffices is precisely the challenge. -/
namespace Talmud.OneKidneyAndTheTimeOfLoss
open Catalog

def paragraph21 : List String := ["והא", "דומיא", "דשלש", "קתני", "מה", "שלש", "מעיקרא", "אף", "אחת", "מעיקרא"]
def paragraph22 : List String := ["אלא", "הכא", "ביש", "בריה", "מעיקרא", "קמיפלגי", "מר", "סבר", "יש", "בריה", "באחת", "ומר", "סבר", "אין", "בריה", "באחת"]
def paragraph23 : List String := ["ור'", "יוחנן", "אמר", "דכולי", "עלמא", "אין", "בריה", "באחת", "וחסרון", "מבפנים", "שמיה", "חסרון", "ולא", "קשיא", "כאן", "שחסרה", "קודם", "שחיטה", "כאן", "שחסרה", "לאחר", "שחיטה", "ולאחר", "שחיטה", "קודם", "קבלה", "מי", "שרי"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev missing139 (congenital : Bool) (loss inspection : Nat) := congenital = false ∧ loss ≤ inspection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (l t : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["מה", "שלש", "מעיקרא", "אף", "אחת", "מעיקרא"] ∧
     (words.drop 18).take 8 = ["יש", "בריה", "באחת", "ומר", "סבר", "אין", "בריה", "באחת"]) ∧
    (l ≤ t → ¬ missing139 true l t ∧ missing139 false l t) := by
  refine ⟨by decide, ?_⟩
  simp [missing139]

theorem consequence (s l r : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 8 = ["כאן", "שחסרה", "קודם", "שחיטה", "כאן", "שחסרה", "לאחר", "שחיטה"] ∧
     (words.drop 48).take 6 = ["ולאחר", "שחיטה", "קודם", "קבלה", "מי", "שרי"]) ∧
    (s < l → l < r → ¬ missing139 false l s ∧ missing139 false l r) := by
  refine ⟨by decide, ?_⟩
  simp [missing139]; omega

end Talmud.OneKidneyAndTheTimeOfLoss
