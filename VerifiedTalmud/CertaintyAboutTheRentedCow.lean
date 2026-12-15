import VerifiedTalmud.Catalog
/-! 97b:1–4. Record payment in half-values and a separate oath flag. Use the mishna’s claims of borrowing and rental under its assumed conditions. Assume the renter takes any required oath. The second coordinate marks that requirement. -/
namespace Talmud.CertaintyAboutTheRentedCow
open Catalog

def paragraph1 : List String := ["בשעה", "שהיתה", "שאולה", "מתה", "והלה", "אומר", "איני", "יודע", "חייב"]
def paragraph2 : List String := ["השוכר", "אומר", "שכורה", "מתה", "ביום", "שהיתה", "שכורה", "מתה", "בשעה", "שהיתה", "שכורה", "מתה", "והלה", "אומר", "איני", "יודע", "פטור"]
def paragraph3 : List String := ["זה", "אומר", "שאולה", "וזה", "אומר", "שכורה", "ישבע", "השוכר", "ששכורה", "מתה"]
def paragraph4 : List String := ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע", "יחלוקו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev ruling (owner renter : Bool) : Nat × Bool := if renter then (0,owner) else (if owner then 2 else 1,false)

theorem textualCase (o : Bool) :
    ((words.drop 0).take 9 = ["בשעה", "שהיתה", "שאולה", "מתה", "והלה", "אומר", "איני", "יודע", "חייב"] ∧
     (words.drop 17).take 9 = ["בשעה", "שהיתה", "שכורה", "מתה", "והלה", "אומר", "איני", "יודע", "פטור"]) ∧
    ((ruling o (!o)).1 = if o then 2 else 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 26).take 10 = ["זה", "אומר", "שאולה", "וזה", "אומר", "שכורה", "ישבע", "השוכר", "ששכורה", "מתה"] ∧
     (words.drop 36).take 9 = ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע", "יחלוקו:"]) ∧
    (ruling true true = (0,true) ∧ ruling false false = (1,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CertaintyAboutTheRentedCow
