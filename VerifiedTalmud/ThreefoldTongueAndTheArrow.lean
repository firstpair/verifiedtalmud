import VerifiedTalmud.Catalog
/-! 15b:21–23. In the West they say the third tongue kills three: the one who tells it, the one who accepts it and the one it is about. The derivation asks whether the tongue, like an arrow, kills only up to forty or fifty cubits; the definition takes the larger of the two distances. -/
namespace Talmud.ThreefoldTongueAndTheArrow
open Catalog

def paragraph21 : List String := ["במערבא", "אמרי", "לשון", "תליתאי", "קטיל", "תליתאי", "הורג", "למספרו", "ולמקבלו", "ולאומרו"]
def paragraph22 : List String := ["א\"ר", "חמא", "ברבי", "חנינא", "מאי", "דכתיב", "(משלי", "יח,", "כא)", "מות", "וחיים", "ביד", "לשון", "וכי", "יש", "יד", "ללשון", "לומר", "לך", "מה", "יד", "ממיתה", "אף", "לשון", "ממיתה", "אי", "מה", "יד", "אינה", "ממיתה", "אלא", "בסמוך", "לה", "אף", "לשון", "אינה", "ממיתה", "אלא", "בסמוך", "לה", "ת\"ל", "חץ", "שחוט", "לשונם"]
def paragraph23 : List String := ["אי", "מה", "חץ", "עד", "ארבעים", "וחמשים", "אמה", "אף", "לשון", "עד", "ארבעים", "וחמשים", "אמה", "תלמוד", "לומר", "שתו", "בשמים", "פיהם", "ולשונם", "תהלך", "בארץ"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev victims (speaker receiver subject : Nat) : Nat := speaker + receiver + subject
abbrev arrowReach (forty fifty : Nat) : Nat := max forty fifty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 11).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (s r t : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 2).take 4 = ["לשון", "תליתאי", "קטיל", "תליתאי"]) ∧
    (victims 1 1 1 = 3 ∧ victims s r t = s + r + t) := by
  refine ⟨by decide, ?_⟩
  unfold victims
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 57).take 4 = ["עד", "ארבעים", "וחמשים", "אמה"]) ∧
    (arrowReach 40 50 = 50 ∧ arrowReach a b ≥ a) := by
  refine ⟨by decide, ?_⟩
  unfold arrowReach
  omega

end Talmud.ThreefoldTongueAndTheArrow
