import VerifiedTalmud.Catalog
/-! 164a:4–5, 164a:6, 164a:7–8, 164a:9. In the objection to Rav after Abaye’s explanation, the declaration records that signatures were on an erasure while the body was on fresh parchment. Test when a later description of the body conflicts with that record. Compare only the three positions proposed for the attestation. The answer locates it between the two signatures. Use a once-erased area under the signatures as the reference for comparing the body. Signatures on untouched parchment lack that reference. The passage treats erasure appearance as sheet-dependent. Require both a comparable erasure and the same sheet. -/
namespace Talmud.ComparingErasedSurfaces
open Catalog

def paragraph4 : List String := ["מיתיבי", "הוא", "על", "הנייר", "ועדיו", "על", "המחק", "כשר", "וניחוש", "דלמא", "מחיק", "ליה", "וכתיב", "מאי", "דבעי", "והוי", "ליה", "הוא", "ועדיו", "על", "המחק"]
def paragraph5 : List String := ["דכתבי", "הכי", "אנחנא", "סהדי", "חתמנא", "על", "מחקא", "ושטרא", "כתב", "על", "ניירא"]
def paragraph6 : List String := ["דכתבי", "היכא", "אי", "מלתחת", "גייז", "ליה", "אי", "עילאי", "מחיק", "ליה", "דכתבי", "בין", "סהדא", "לסהדא"]
def paragraph7 : List String := ["אי", "הכי", "אימא", "סיפא", "הוא", "על", "המחק", "ועדיו", "על", "הנייר", "פסול", "אמאי", "פסול", "הכא", "נמי", "נכתבו", "הכי", "אנחנא", "סהדי", "חתמנא", "על", "ניירא", "ושטרא", "על", "מחקא"]
def paragraph8 : List String := ["[השתא", "נמי]", "מאי", "אמרת", "מוחק", "חוזר", "ומוחק", "הא", "אמרת", "אינו", "דומה", "נמחק", "פעם", "אחת", "לנמחק", "שתי", "פעמים", "הני", "מילי", "היכא", "דחתימי", "סהדי", "אמחקא", "היכא", "דלא", "חתימי", "סהדי", "אמחקא", "אלא", "אניירא", "לא", "ידיע"]
def paragraph9 : List String := ["וליתי", "מגילתא", "אחריתי", "ולמחוק", "ולידמי", "לא", "דמי", "מחקא", "דהא", "מגילתא", "למחקא", "דהא", "מגילתא"]
def context164ap3 : List String := ["אמר", "אביי", "קסבר", "רב", "אין", "העדים", "חותמין", "על", "המחק", "אלא", "אם", "כן", "נמחק", "בפניהם"]
def context164ap1 : List String := ["ואם", "תאמר", "מוחק", "וחוזר", "ומוחק", "אינו", "דומה", "נמחק", "פעם", "אחת", "לנמחק", "שתי", "פעמים"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

inductive Place where
  | above | between | below
  deriving DecidableEq
def conformsToNote (erasedBody erasedSignatures : Bool) := !erasedBody && erasedSignatures
def protectedNote (p : Place) := decide (p = .between)
def reference (onSameSheet erasedSignatures : Bool) := onSameSheet && erasedSignatures

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context164ap3.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav» then decide ((context164ap3.drop 2).take 2 = ["קסבר", "רב"]) else
  false

theorem declaration (reportedErased : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["הוא", "על", "הנייר", "ועדיו", "על", "המחק", "כשר"] ∧
     (words.drop 23).take 9 = ["אנחנא", "סהדי", "חתמנא", "על", "מחקא", "ושטרא", "כתב", "על", "ניירא"]) ∧
    ((conformsToNote reportedErased true = false ↔ reportedErased = true) ∧ conformsToNote reportedErased false = false) := by
  refine ⟨by decide, ?_⟩
  cases reportedErased <;> decide

theorem placement (p : Place) :
    ((words.drop 34).take 12 = ["אי", "מלתחת", "גייז", "ליה", "אי", "עילאי", "מחיק", "ליה", "דכתבי", "בין", "סהדא", "לסהדא"]) ∧
    ((protectedNote p = true ↔ p ≠ .above ∧ p ≠ .below)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem reverse (same : Bool) :
    (inPassage «rav» = true ∧
     (context164ap1.drop 5).take 8 = ["אינו", "דומה", "נמחק", "פעם", "אחת", "לנמחק", "שתי", "פעמים"] ∧
     (words.drop 50).take 7 = ["הוא", "על", "המחק", "ועדיו", "על", "הנייר", "פסול"] ∧
     (words.drop 90).take 4 = ["היכא", "דחתימי", "סהדי", "אמחקא"]) ∧
    (reference same false = false ∧ reference same true = same) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem otherSheet (erased : Bool) :
    ((words.drop 108).take 8 = ["לא", "דמי", "מחקא", "דהא", "מגילתא", "למחקא", "דהא", "מגילתא"]) ∧
    (reference false erased = false ∧ reference true erased = erased) := by
  refine ⟨by decide, ?_⟩
  cases erased <;> decide

end Talmud.ComparingErasedSurfaces
