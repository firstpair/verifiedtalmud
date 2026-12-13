import VerifiedTalmud.Catalog
/-! 12b:3–5. Treat each common position as one matched pair. At most four can be paired on an ordinary day. Count unmatched garments on both sides. This counts positions only. The dispute about the material of the belt lies within the corresponding positions. -/
namespace Talmud.PriestlyGarmentScope
open Catalog

def paragraph3 : List String := ["תסתיים", "דרבי", "הוא", "דאמר", "של", "כלאים", "דתניא", "אין", "בין", "כהן", "גדול", "לכהן", "הדיוט", "אלא", "אבנט", "דברי", "רבי", "ר'", "אלעזר", "בר'", "שמעון", "אומר", "אף", "לא", "אבנט", "אימת", "אי", "נימא", "בשאר", "ימות", "השנה", "טובא", "איכא", "כהן", "גדול", "משמש", "בשמונה", "והדיוט", "בארבעה"]
def paragraph4 : List String := ["אלא", "לאו", "ביום", "הכפורים"]
def paragraph5 : List String := ["אמרי", "לא", "לעולם", "בשאר", "ימות", "השנה", "ובהנך", "דשוין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def extra (shared : Nat) := (8-shared) + (4-shared)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 1 = ["רבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 18).take 1 = ["אלעזר"]) else
  false

theorem textualCase (shared : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 33).take 6 = ["כהן", "גדול", "משמש", "בשמונה", "והדיוט", "בארבעה"] ∧
     (words.drop 31).take 2 = ["טובא", "איכא"]) ∧
    (shared ≤ 4 → 4 ≤ extra shared) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

theorem consequence (shared : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 13).take 2 = ["אלא", "אבנט"] ∧
     (words.drop 22).take 3 = ["אף", "לא", "אבנט"] ∧
     (words.drop 49).take 2 = ["ובהנך", "דשוין"]) ∧
    (shared ≤ 4 → (extra shared = 4 ↔ shared = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

end Talmud.PriestlyGarmentScope
