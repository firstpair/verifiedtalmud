import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7b:14–15. Use the reported rule that splashes before application require washing and ones from residue afterward do not. Delaying application changes the decision only in the half-open interval from the original time to the new time. A time separating a splash that requires washing from one that does not exists exactly when the former is earlier. -/
namespace Talmud.RavaAndTheMomentOfSprinkling
open Catalog

def paragraph14 : List String := ["מן", "הדם", "שבענין", "למעוטי", "מאי", "אמר", "רבא", "למעוטי", "שירים", "שבאצבע", "מסייע", "ליה", "לר\"א", "דאמר", "שירים", "שבאצבע", "פסולין"]
def paragraph15 : List String := ["א\"ל", "רבין", "בר", "רב", "אדא", "לרבא", "אמרי", "תלמידך", "אמר", "רב", "עמרם", "תניא", "היה", "מזה", "ונתזה", "הזאה", "מידו", "אם", "עד", "שלא", "הזה", "טעון", "כיבוס", "משהזה", "אין", "טעון", "כיבוס"]

def words : List String := paragraph14 ++ paragraph15
def wash (splash application : Nat) := splash < application

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  if p = «rav-amram» then decide ((words.drop 26).take 2 = ["רב", "עמרם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((paragraph15.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  false

theorem textualCase (s t u : Nat) :
    (participant «ravin-b-rav-adda» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 14).take 3 = ["שירים", "שבאצבע", "פסולין"] ∧
     (words.drop 34).take 10 = ["אם", "עד", "שלא", "הזה", "טעון", "כיבוס", "משהזה", "אין", "טעון", "כיבוס"]) ∧
    (t ≤ u → (¬ wash s t ∧ wash s u ↔ t ≤ s ∧ s < u))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold wash
  omega

theorem consequence (s r : Nat) :
    (participant «ravin-b-rav-adda» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 29).take 5 = ["היה", "מזה", "ונתזה", "הזאה", "מידו"] ∧
     (words.drop 34).take 10 = ["אם", "עד", "שלא", "הזה", "טעון", "כיבוס", "משהזה", "אין", "טעון", "כיבוס"]) ∧
    ((∃ t, wash s t ∧ ¬ wash r t) ↔ s < r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold wash; constructor
  · rintro ⟨t,h,k⟩; omega
  · intro h; exact ⟨r,h,by omega⟩

end Talmud.RavaAndTheMomentOfSprinkling
