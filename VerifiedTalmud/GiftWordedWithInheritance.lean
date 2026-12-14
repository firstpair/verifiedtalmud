import VerifiedTalmud.Catalog
/-! 129a:4–6. View 1 is the limitation attached to Rabbi Yoḥanan’s statement reported by Rav Dimi: one person and one field only. View 2 is Rabbi Elazar’s: one person and two fields, or one field and two people, also take effect, but not two fields and two people. He is taken as the amora ben Pedat, who disputes Rabbi Yoḥanan here. -/
namespace Talmud.GiftWordedWithInheritance
open Catalog

def paragraph4 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "תנתן", "שדה", "פלונית", "לפלוני", "ויירשה", "זו", "היא", "מתנה", "בתחלה", "יירשה", "ותנתן", "לו", "זו", "היא", "מתנה", "בסוף", "יירשה", "ותנתן", "לו", "ויירשה", "זו", "היא", "מתנה", "באמצע"]
def paragraph5 : List String := ["ודוקא", "באדם", "אחד", "ושדה", "אחת", "אבל", "באדם", "אחד", "ושתי", "שדות", "שדה", "אחת", "ושני", "בני", "אדם", "לא"]
def paragraph6 : List String := ["ר'", "אלעזר", "אומר", "אפי'", "אדם", "אחד", "ושתי", "שדות", "שדה", "אחת", "ושני", "בני", "אדם", "אבל", "בשתי", "שדות", "ושני", "בני", "אדם", "לא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev holds (view persons fields : Nat) : Bool := if view == 1 then persons == 1 && fields == 1 else !(persons == 2 && fields == 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 4 = ["אמר", "רבי", "יוחנן", "תנתן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 48).take 2 = ["אלעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 5 = ["ודוקא", "באדם", "אחד", "ושדה", "אחת"]) ∧
    (holds 1 1 1 = true ∧ holds 1 1 2 = false ∧ holds 1 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 60).take 7 = ["אבל", "בשתי", "שדות", "ושני", "בני", "אדם", "לא"]) ∧
    (holds 2 1 2 = true ∧ holds 2 2 1 = true ∧ holds 2 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftWordedWithInheritance
