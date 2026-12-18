import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DecreeLedger
open Catalog
set_option autoImplicit false

def total (p : Person) (b n : Nat) := (p=«rabbi-yose-b-chalafta» ∧ b=17 ∧ n=b+1) ∨ (p=«rabbi-meir» ∧ b=18 ∧ n+1=b+1)

def attribution4 : List String := ["ואידך", "אמר", "באלי", "אמר", "אבימי", "סנוותאה", "פתן", "ושמנן", "ויינן", "ובנותיהן", "כולן", "מי\"ח", "דבר", "הן", "הניחא", "לרבי", "מאיר", "אלא", "לר'", "יוסי", "שבסרי", "הויין", "איכא", "הא", "דרב", "אחא", "בר", "אדא", "דאמר", "רב", "אחא", "בר", "אדא", "אמר", "ר'", "יצחק", "גזרו", "על", "פתן", "משום", "שמנן", "ועל", "שמנן", "משום", "יינן"]
def attribution5 : List String := ["על", "פתן", "משום", "שמנן", "מאי", "אולמיה", "דשמן", "מפת", "אלא", "גזרו", "על", "פתן", "ושמנן", "משום", "יינן", "ועל", "יינן", "משום", "בנותיהן", "ועל", "בנותיהן", "משום", "דבר", "אחר", "ועל", "דבר", "אחר", "משום", "דבר", "אחר", "מאי", "דבר", "אחר", "אמר", "רב", "נחמן", "בר", "יצחק", "גזרו", "על", "תינוק", "נכרי", "שמטמא", "בזיבה", "שלא", "יהא", "תינוק", "ישראל", "רגיל", "אצלו", "במשכב", "זכור", "אי", "הכי", "לר\"מ", "נמי", "תשסרי", "הויין", "אוכלין", "וכלים", "שנטמאו", "במשקין", "בחדא", "חשיב", "להו:"]

def participant (p : Person) : Bool :=
  if p = «bali» then decide ((attribution4.drop 2).take 1 = ["באלי"]) else
  if p = «avimi-of-sanvata» then decide ((attribution4.drop 4).take 2 = ["אבימי", "סנוותאה"]) else
  if p = «rav-aha-b-adda» then decide ((attribution4.drop 28).take 5 = ["דאמר", "רב", "אחא", "בר", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution4.drop 34).take 2 = ["ר'", "יצחק"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution5.drop 34).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem balance (a b m n : Nat) (x : total «rabbi-meir» a m) (y : total «rabbi-yose-b-chalafta» b n) : (participant «bali» = true ∧
     participant «avimi-of-sanvata» = true ∧
     participant «rav-aha-b-adda» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (a=b+1 ∧ m=n ∧ n=18) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold total at *
  grind

theorem unique (a m k : Nat) (x : total «rabbi-meir» a m) : (participant «bali» = true ∧
     participant «avimi-of-sanvata» = true ∧
     participant «rav-aha-b-adda» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (a+1=m+k ↔ k=1) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold total at *
  grind

end Talmud.DecreeLedger
