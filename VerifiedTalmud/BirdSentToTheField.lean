import VerifiedTalmud.Catalog
/-! 57b:3–4. First flag: the bird was sent away; second: the verse likens it to a field. A field is permitted, so the bird sent “into the field” is permitted too. The school of Rabbi Yishmael (דבי ר׳ ישמעאל) is taken as the Tanna rabbi-yishmael-b-elisha. The definite article: had the verse wanted only one teaching it would write “field”; “the field” yields two (where it is released, and that it is permitted). -/
namespace Talmud.BirdSentToTheField
open Catalog

def paragraph3 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "דאמר", "קרא", "(ויקרא", "יד,", "ז)", "ושלח", "על", "פני", "השדה", "כשדה", "מה", "שדה", "מותרת", "אף", "האי", "נמי", "מותרת", "האי", "שדה", "להכי", "הוא", "דאתא", "ההוא", "מיבעי", "ליה", "לכדתניא", "שדה", "שלא", "יעמוד", "ביפו", "ויזרקנה", "לים", "בגבת", "ויזרקנה", "למדבר", "ושלא", "יעמוד", "חוץ", "לעיר", "ויזרקנה", "בתוך", "העיר", "אלא", "כל", "שעומד", "בעיר", "ויזרקנה", "חוץ", "לחומה"]
def paragraph4 : List String := ["ואידך", "א\"כ", "ניכתוב", "קרא", "שדה", "מאי", "השדה", "שמע", "מינה", "תרתי"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayBenefit (sentAway likeField : Bool) : Bool := sentAway && likeField
abbrev lessons (definiteArticle : Bool) : Nat := if definiteArticle then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 7 = ["מה", "שדה", "מותרת", "אף", "האי", "נמי", "מותרת"]) ∧
    (mayBenefit true true = true ∧ mayBenefit true false = false ∧ mayBenefit false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 60).take 3 = ["שמע", "מינה", "תרתי"]) ∧
    (lessons true = 2 ∧ lessons false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdSentToTheField
