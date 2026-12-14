import VerifiedTalmud.Catalog
/-! 19b:8–9. The word for growing hair links the mourner to the nazirite. The nazirite’s thirty days carry over. Rav Mattana counts its letters: yod is ten and heh is five, each twice. -/
namespace Talmud.ThirtyDaysFromTheNazirite
open Catalog

def paragraph8 : List String := ["שלשים", "יום", "מנלן", "יליף", "פרע", "פרע", "מנזיר", "כתיב", "הכא", "(ויקרא", "י,", "ו)", "ראשיכם", "אל", "תפרעו", "וכתיב", "התם", "(במדבר", "ו,", "ה)", "גדל", "פרע", "שער", "ראשו", "מה", "להלן", "שלשים", "אף", "כאן", "שלשים"]
def paragraph9 : List String := ["והתם", "מנלן", "אמר", "רב", "מתנה", "סתם", "נזירות", "שלשים", "יום", "מאי", "טעמא", "אמר", "קרא", "(במדבר", "ו,", "ה)", "קדוש", "יהיה", "יהיה", "בגימטריא", "תלתין", "הוו"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 32).take 3 = ["אמר", "רב", "מתנה"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 24).take 6 = ["מה", "להלן", "שלשים", "אף", "כאן", "שלשים"]) ∧
    (n = 30 → m = n → m = 30) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y h : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 48).take 4 = ["יהיה", "בגימטריא", "תלתין", "הוו"]) ∧
    (y = 10 → h = 5 → y + h + y + h = 30) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirtyDaysFromTheNazirite
