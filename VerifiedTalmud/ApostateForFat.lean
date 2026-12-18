import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:12–15. The second flag is the view that such apostasy extends to blood. This is the first proposal for the difference between the two teachings. On Rava’s statement the extension is denied by all, so the dispute must concern another case. -/
namespace Talmud.ApostateForFat
open Catalog

def paragraph12 : List String := ["ת\"ר", "מעם", "הארץ", "פרט", "למומר"]
def paragraph13 : List String := ["ר\"ש", "בר", "יוסי", "אומר", "משום", "ר\"ש", "(ויקרא", "ד,", "כב)", "אשר", "לא", "תעשינה", "בשגגה", "ואשם", "השב", "בידיעתו", "מביא", "קרבן", "על", "שגגתו", "לא", "שב", "בידיעתו", "אינו", "מביא", "קרבן", "על", "שגגתו"]
def paragraph14 : List String := ["מאי", "בינייהו", "א\"ר", "המנונא", "מומר", "לאכול", "חלב", "ומביא", "קרבן", "על", "הדם", "איכא", "בינייהו", "מ\"ס", "כיון", "דמומר", "לאכול", "חלב", "לדם", "נמי", "מומר", "הוי", "ומ\"ס", "לדם", "מיהא", "שב", "בידיעתו", "הוא"]
def paragraph15 : List String := ["והא", "רבא", "אמר", "דכולי", "עלמא", "מומר", "לאכול", "חלב", "לא", "הוי", "מומר", "לדם", "אלא", "הכא", "באוכל", "נבלה", "לתאבון", "ונתחלף", "לו", "בשומן", "ואכלו", "קמיפלגי", "מר", "סבר", "כיון", "דלתאבון", "אכיל", "במזיד", "מומר", "הוא", "ומ\"ס", "כיון", "דאילו", "אשכח", "דהיתרא", "לא", "אכל", "דאיסורא", "לאו", "מומר", "הוא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev brings (apostateForFat spreads : Bool) := !(apostateForFat && spreads)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 62).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-bar-yosei-horayot» then decide ((paragraph13.drop 0).take 3 = ["ר\"ש", "בר", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((paragraph13.drop 4).take 2 = ["משום", "ר\"ש"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph14.drop 3).take 1 = ["המנונא"]) else
  false

theorem textualCase (e : Bool) :
    (participant «rabbi-shimon-bar-yosei-horayot» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["מעם", "הארץ", "פרט", "למומר"] ∧
     (words.drop 37).take 7 = ["מומר", "לאכול", "חלב", "ומביא", "קרבן", "על", "הדם"]) ∧
    (brings true e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (participant «rabbi-shimon-bar-yosei-horayot» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 66).take 7 = ["מומר", "לאכול", "חלב", "לא", "הוי", "מומר", "לדם"]) ∧
    (brings a false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ApostateForFat
