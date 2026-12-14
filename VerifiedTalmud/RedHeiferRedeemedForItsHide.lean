import VerifiedTalmud.Catalog
/-! 11b:8–9. The first flag marks a common case and the second an expensive animal. Rabba concedes a stipulation for the heifer only because its price is high. The first flag marks a heifer that died and the second that its hide can still be used. Redemption of the dead animal is for its hide. Rav Kahana, who adds a proverb, is left unlinked because several sages bear that name. -/
namespace Talmud.RedHeiferRedeemedForItsHide
open Catalog

def paragraph8 : List String := ["אלא", "שאני", "פרה", "הואיל", "ודמיה", "יקרין"]
def paragraph9 : List String := ["אמר", "מר", "מתה", "תפדה", "וכי", "פודין", "את", "הקדשים", "להאכילן", "לכלבים", "אמר", "רב", "משרשיא", "משום", "עורה", "וקיימי", "ב\"ד", "ומתנו", "אדעתא", "דעורה", "אמר", "רב", "כהנא", "אמרי", "אינשי", "מגמלא", "אונה"]

def words : List String := paragraph8 ++ paragraph9
abbrev stipulates (common costly : Bool) := common || costly
abbrev mayRedeem (dead hideUsable : Bool) := !dead || hideUsable

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 17).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 6 = ["אלא", "שאני", "פרה", "הואיל", "ודמיה", "יקרין"]) ∧
    (stipulates c k = false ↔ c = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 19).take 2 = ["משום", "עורה"]) ∧
    (mayRedeem true h = h ∧ mayRedeem false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RedHeiferRedeemedForItsHide
