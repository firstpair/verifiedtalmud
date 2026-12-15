import VerifiedTalmud.Catalog
/-! 13a:1–3. Apply the priority of the one effecting atonement uniformly across the rites. Combine the first priority with the sin offering’s precedence over an accompanying burnt offering. -/
namespace Talmud.OrderingTheThreePendingBulls
open Catalog

def paragraph1 : List String := ["פר", "כהן", "משוח", "ופר", "עדה", "כו':", "מנא", "הני", "מילי", "דת\"ר", "(ויקרא", "ד,", "כא)", "ושרף", "אותו", "כאשר", "שרף", "את", "הפר", "הראשון", "מה", "ת\"ל", "הראשון", "שיהא", "ראשון", "קודם", "לפר", "העדה", "בכל", "מעשיו"]
def paragraph2 : List String := ["ת\"ר", "פר", "כהן", "משיח", "ופר", "העדה", "עומדים", "פר", "כהן", "משיח", "קודם", "לפר", "העדה", "בכל", "מעשיו", "הואיל", "ומשיח", "מכפר", "ועדה", "מתכפרת", "דין", "הוא", "שיקדים", "המכפר", "למתכפר", "וכן", "הוא", "אומר", "(ויקרא", "טז,", "יז)", "וכפר", "בעדו", "ובעד", "ביתו", "ובעד", "כל", "קהל", "ישראל"]
def paragraph3 : List String := ["פר", "העלם", "דבר", "של", "צבור", "קודם", "לפר", "של", "עבודת", "כוכבים", "מ\"ט", "האי", "חטאת", "והאי", "עולה", "ותניא", "(ויקרא", "ה,", "ח)", "והקריב", "את", "אשר", "לחטאת", "ראשונה", "מה", "ת\"ל", "אם", "ללמד", "שתהא", "חטאת", "ראשונה", "הרי", "כבר", "נאמר", "ואת", "השני", "יעשה", "עולה", "כמשפט", "אלא", "זה", "בנה", "אב", "שיהו", "כל", "חטאות", "קודמות", "לעולות", "הבאים", "עמהם", "וקיי\"ל", "דאפילו", "חטאת", "העוף", "קודמת", "לעולת", "בהמה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Bull where | priest | community | idolatry deriving DecidableEq
open Bull
abbrev rank : Bull → Nat | priest => 0 | community => 1 | idolatry => 2
abbrev precedes (a b : Bull) := rank a < rank b

theorem textualCase  :
    ((words.drop 23).take 7 = ["שיהא", "ראשון", "קודם", "לפר", "העדה", "בכל", "מעשיו"] ∧
     (words.drop 50).take 5 = ["דין", "הוא", "שיקדים", "המכפר", "למתכפר"]) ∧
    (precedes priest community ∧ ¬ precedes community priest) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 10 = ["פר", "העלם", "דבר", "של", "צבור", "קודם", "לפר", "של", "עבודת", "כוכבים"] ∧
     (words.drop 112).take 7 = ["שיהו", "כל", "חטאות", "קודמות", "לעולות", "הבאים", "עמהם"]) ∧
    (precedes priest idolatry ∧ precedes community idolatry ∧ (∀ b, ¬ precedes idolatry b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩; intro b; cases b <;> decide

end Talmud.OrderingTheThreePendingBulls
