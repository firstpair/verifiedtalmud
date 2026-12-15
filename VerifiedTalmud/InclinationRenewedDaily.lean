import VerifiedTalmud.Catalog
/-! 30b:6–7. It renews itself against a person every day; the abbrev counts renewals over a number of days at one a day. Rav Yitzḥak is taken as the catalog’s rabbi-yitzhak, whose aliases include Rav Yitzḥak. The first flag marks the Holy One’s help, the second his own effort. Without that help he cannot overcome it. The paragraph’s speaker, written ר"ש בן לוי, is left unnamed. -/
namespace Talmud.InclinationRenewedDaily
open Catalog

def paragraph6 : List String := ["ת\"ר", "קשה", "יצר", "הרע", "שאפילו", "יוצרו", "קראו", "רע", "שנאמר", "(בראשית", "ח,", "כא)", "כי", "יצר", "לב", "האדם", "רע", "מנעוריו", "אמר", "רב", "יצחק", "יצרו", "של", "אדם", "מתחדש", "עליו", "בכל", "יום", "שנאמר", "(בראשית", "ו,", "ה)", "רק", "רע", "כל", "היום"]
def paragraph7 : List String := ["ואמר", "ר\"ש", "בן", "לוי", "יצרו", "של", "אדם", "מתגבר", "עליו", "בכל", "יום", "ומבקש", "המיתו", "שנאמר", "(תהלים", "לז,", "לב)", "צופה", "רשע", "לצדיק", "ומבקש", "להמיתו", "ואלמלא", "הקב\"ה", "עוזרו", "אין", "יכול", "לו", "שנאמר", "אלהים", "לא", "יעזבנו", "בידו"]

def words : List String := paragraph6 ++ paragraph7
abbrev renewals (days perDay : Nat) : Nat := days * perDay
abbrev withstands (helped alone : Bool) : Bool := helped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 19).take 2 = ["רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 7 = ["יצרו", "של", "אדם", "מתחדש", "עליו", "בכל", "יום"]) ∧
    (renewals 30 1 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 61).take 3 = ["אין", "יכול", "לו"]) ∧
    (withstands false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InclinationRenewedDaily
