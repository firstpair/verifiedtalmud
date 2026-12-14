import VerifiedTalmud.Catalog
/-! 77b:6–8. The first flag marks an existing prohibition, the second a new one wider in scope. Rav Ḥana bar Rav Ketina explains that zona is wider since it also disqualifies her to an Israelite; he has no catalog entry and is not linked. Widow, divorcée, ḥalala and zona, one each. -/
namespace Talmud.ZonaAddsAProhibition
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "האי", "תנא", "איסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "מוסיף", "אית", "ליה"]
def paragraph7 : List String := ["אלמנה", "אסורה", "לכהן", "גדול", "ושריא", "לכהן", "הדיוט", "הויא", "לה", "גרושה", "מיגו", "דאיתוסף", "לה", "איסורא", "לגבי", "כהן", "הדיוט", "איתוסף", "לה", "איסורא", "לגבי", "כהן", "גדול", "ועדיין", "שריא", "למיכל", "בתרומה", "הויא", "לה", "חללה", "מיגו", "דאיתוסף", "איסורא", "למיכל", "בתרומה", "איתוסף", "איסורא", "לגבי", "כהן", "גדול"]
def paragraph8 : List String := ["אלא", "זונה", "מאי", "איסור", "מוסיף", "אית", "בה", "אמר", "רב", "חנא", "בר", "רב", "קטינא", "הואיל", "ושם", "זנות", "פוסל", "בישראל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev added (prohibitionExists widerScope : Bool) := !prohibitionExists || widerScope
abbrev stages (widow divorcee halala zona : Nat) : Nat := widow + divorcee + halala + zona

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 12 = ["האי", "תנא", "איסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "מוסיף", "אית", "ליה"]) ∧
    (added true true = true ∧ added true false = false ∧ added false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 10 = ["אלמנה", "אסורה", "לכהן", "גדול", "ושריא", "לכהן", "הדיוט", "הויא", "לה", "גרושה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → stages a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

end Talmud.ZonaAddsAProhibition
