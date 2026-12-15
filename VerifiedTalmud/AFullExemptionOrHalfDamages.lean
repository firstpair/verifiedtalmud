import VerifiedTalmud.Catalog
/-! 53b:11–12. Count only this head of liability. The cited vessel exemption leaves the full amount unpaid. For a positive loss of twice h, compare payment of one half with complete exemption. -/
namespace Talmud.AFullExemptionOrHalfDamages
open Catalog

def paragraph11 : List String := ["אלא", "בעלים", "מטפלין", "בנבילה", "מנא", "ליה", "נפקא", "ליה", "מן", "והמת", "יהיה", "לו", "דשור", "מאי", "חזית", "דוהמת", "יהיה", "לו", "דשור", "מפקת", "ליה", "לבעלים", "מטפלין", "בנבילה", "והמת", "יהיה", "לו", "דבור", "מפקת", "ליה", "למי", "שהמת", "שלו", "איפוך", "אנא"]
def paragraph12 : List String := ["מסתברא", "פטור", "גבי", "בור", "הואיל", "ופטר", "בו", "את", "הכלים", "אדרבה", "פטור", "גבי", "שור", "שכן", "פטר", "בו", "חצי", "נזק", "כוליה", "נזק", "מיהת", "לא", "אשכחן:"]

def words : List String := paragraph11 ++ paragraph12
abbrev pitVessels (_harm : Nat) : Nat := 0
abbrev oxPayment (half : Nat) := half

theorem textualCase (d : Nat) :
    ((words.drop 24).take 4 = ["והמת", "יהיה", "לו", "דבור"] ∧
     (words.drop 35).take 9 = ["מסתברא", "פטור", "גבי", "בור", "הואיל", "ופטר", "בו", "את", "הכלים"]) ∧
    (d - pitVessels d = d) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (h : Nat) :
    ((words.drop 44).take 9 = ["אדרבה", "פטור", "גבי", "שור", "שכן", "פטר", "בו", "חצי", "נזק"] ∧
     (words.drop 53).take 5 = ["כוליה", "נזק", "מיהת", "לא", "אשכחן:"]) ∧
    (0 < h → pitVessels (2*h) < oxPayment h ∧ 2*h - oxPayment h < 2*h) := by
  refine ⟨by decide, ?_⟩
  unfold pitVessels oxPayment; omega

end Talmud.AFullExemptionOrHalfDamages
