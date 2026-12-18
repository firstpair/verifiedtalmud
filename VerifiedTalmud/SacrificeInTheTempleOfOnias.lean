import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10a:2–5. Rest (Shiloh) is likened to inheritance (Jerusalem): after each there is permission for private altars, on the view that the first sanctity did not consecrate for the future. The flags mark Shiloh and a permanent first sanctity. Rav Mari cited the mishna: after the sanctity of Jerusalem there is no permission for private altars. Only for Jerusalem with permanent sanctity is there no permission. -/
namespace Talmud.SacrificeInTheTempleOfOnias
open Catalog

def paragraph2 : List String := ["גמ׳", "א\"ר", "יצחק", "שמעתי", "שמקריבין", "בבית", "חוניו", "בזמן", "הזה", "קסבר", "בית", "חוניו", "לאו", "בית", "ע\"ז", "היא", "וקא", "סבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבוא"]
def paragraph3 : List String := ["דכתיב", "(דברים", "יב,", "ט)", "כי", "לא", "באתם", "עד", "עתה", "אל", "המנוחה", "ואל", "הנחלה", "מנוחה", "זו", "שילה", "נחלה", "זו", "ירושלים", "מקיש", "נחלה", "למנוחה", "מה", "מנוחה", "יש", "אחריה", "היתר", "אף", "נחלה", "יש", "אחריה", "היתר"]
def paragraph4 : List String := ["אמרו", "ליה", "אמרת", "אמר", "להו", "לא", "אמר", "רבא", "האלהים", "אמרה", "וגמירנא", "לה", "מיניה"]
def paragraph5 : List String := ["ומ\"ט", "קא", "הדר", "ביה", "משום", "קשיא", "דרב", "מרי", "דמותיב", "רב", "מרי", "קדושת", "שילה", "יש", "אחריה", "היתר", "קדושת", "ירושלים", "אין", "אחריה", "היתר", "ועוד", "תנן", "משבאו", "לירושלים", "נאסרו", "הבמות", "ולא", "היה", "להם", "עוד", "היתר", "והיא", "היתה", "לנחלה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev bamotAfter (isShiloh firstSanctityPermanent : Bool) : Bool := isShiloh || !firstSanctityPermanent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  if p = «rava» then decide ((words.drop 65).take 1 = ["רבא"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 80).take 2 = ["רב", "מרי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «חוניו» then decide ((paragraph2.drop 5).take 2 = ["בבית", "חוניו"]) else
  false

theorem textualCase (p : Bool) :
    (participant «חוניו» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 48).take 10 = ["מה", "מנוחה", "יש", "אחריה", "היתר", "אף", "נחלה", "יש", "אחריה", "היתר"]) ∧
    (bamotAfter false false = true ∧ bamotAfter true p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s p : Bool) :
    (participant «חוניו» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 87).take 5 = ["קדושת", "ירושלים", "אין", "אחריה", "היתר"]) ∧
    (bamotAfter false true = false ∧ (bamotAfter s p = false ↔ s = false ∧ p = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.SacrificeInTheTempleOfOnias
