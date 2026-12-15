import VerifiedTalmud.Catalog
/-! 68b:7–11. Compare access through personal priestly status with the additional route through a son before any disqualification. Model the competing disqualification arguments using all prior access versus personal standing alone. The later divorcee argument addresses a separate issue. -/
namespace Talmud.TheSonAndTheAlternativeInference
open Catalog

def paragraph7 : List String := ["אשכחן", "לתרומה", "לכהונה", "מנלן", "אטו", "לויה", "וישראלית", "לא", "לכהונה", "מרבינן", "להו", "דאי", "לתרומה", "בנות", "מיכל", "תרומה", "נינהו"]
def paragraph8 : List String := ["אלמה", "לא", "משכחת", "לה", "דקאכלה", "בשביל", "בנה"]
def paragraph9 : List String := ["בשביל", "בנה", "ק\"ו", "ומה", "כהנת", "דבקדושה", "דנפשה", "אכלה", "פסיל", "לה", "לויה", "וישראלית", "דלא", "אכלה", "אלא", "בשביל", "בנה", "לא", "כ\"ש"]
def paragraph10 : List String := ["והיא", "הנותנת", "כהנת", "דקדיש", "גופה", "פסיל", "לה", "הא", "דלא", "קדיש", "גופה", "לא", "פסיל", "לה", "אלא", "לכהונה", "ק\"ו", "מגרושה", "ומה", "גרושה", "שמותרת", "בתרומה", "אסורה", "לכהונה", "זו", "שאסורה", "בתרומה", "אינו", "דין", "שפסולה", "לכהונה"]
def paragraph11 : List String := ["וכי", "מזהירין", "מן", "הדין", "גלוי", "מילתא", "בעלמא", "הוא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev access (own son : Bool) := own || son
abbrev disputedExtension (own son : Bool) := access own son && !own

theorem textualCase (o s : Bool) :
    ((words.drop 11).take 6 = ["דאי", "לתרומה", "בנות", "מיכל", "תרומה", "נינהו"] ∧
     (words.drop 17).take 7 = ["אלמה", "לא", "משכחת", "לה", "דקאכלה", "בשביל", "בנה"]) ∧
    (access o s ≠ o ↔ o = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (o s : Bool) :
    ((words.drop 36).take 5 = ["דלא", "אכלה", "אלא", "בשביל", "בנה"] ∧
     (words.drop 50).take 7 = ["הא", "דלא", "קדיש", "גופה", "לא", "פסיל", "לה"]) ∧
    (disputedExtension o s = true ↔ access o s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.TheSonAndTheAlternativeInference
