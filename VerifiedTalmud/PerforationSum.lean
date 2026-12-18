import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PerforationSum
open Catalog
set_option autoImplicit false

def major (p : Person) (a b c : Nat) := p=«rav» ∧ 2*(a+b)>c

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "ניקבה", "כנפה", "מצטרפים", "לרובא"]
def attribution3 : List String := ["מתיב", "רב", "ירמיה", "ובגולגולת", "שיש", "בה", "נקב", "אחד", "ארוך", "אפילו", "יש", "בה", "נקבים", "הרבה", "מצטרפים", "למלא", "מקדח", "אלמא", "כיון", "דשיעורה", "מלא", "מקדח", "למלא", "מקדח", "מצטרפין", "ה\"נ", "כיון", "דשיעוריה", "כאיסר", "לכאיסר", "מצטרפין"]
def attribution4 : List String := ["אישתמיטתיה", "הא", "דאמר", "רבי", "חלבו", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "נקבים", "שיש", "בהן", "חסרון", "מצטרפין", "לכאיסר", "ושאין", "בהן", "חסרון", "מצטרפין", "לרובא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 1).take 2 = ["רב", "ירמיה"]) else
  if p = «rabbi-helbo» then decide ((attribution4.drop 3).take 2 = ["רבי", "חלבו"]) else
  if p = «rav-hama-b-gurya» then decide ((attribution4.drop 6).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  false

theorem margin (a b c : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true) ∧
    (major «rav» a b c ↔ c-2*a<2*b ∨ c<2*a) := by
  refine ⟨by decide, ?_⟩
  unfold major at *
  grind

theorem tie (a b c : Nat) (x : 2*(a+b)=c) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true) ∧
    (¬major «rav» a b c ∧ major «rav» (a+1) b c) := by
  refine ⟨by decide, ?_⟩
  unfold major at *
  grind

end Talmud.PerforationSum
