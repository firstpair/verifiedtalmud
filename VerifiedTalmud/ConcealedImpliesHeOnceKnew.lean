import VerifiedTalmud.Catalog
/-! 5a:8–10. The first flag marks the verb form ונעלם (“it became concealed”), the second the form עלומה (“it is concealed”). Rava infers prior knowledge because the verse does not say “and it is concealed from him”; Abaye objects from the sota and from the Torah. The first flag marks a husband free of sin, the second that the wife is a suspected sota. Abaye cites the baraita: the waters test her only when the husband is free of sin, so a husband who knew of her conduct would make the ordeal void. -/
namespace Talmud.ConcealedImpliesHeOnceKnew
open Catalog

def paragraph8 : List String := ["אמר", "מר", "ונעלם", "מכלל", "שידע", "מאי", "משמע", "אמר", "רבא", "מדלא", "כתיב", "והיא", "עלומה", "ממנו"]
def paragraph9 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "גבי", "סוטה", "דכתיב", "(במדבר", "ה,", "יג)", "ונעלם", "מעיני", "אישה", "מכלל", "דהוי", "ידע", "מעיקרא", "אי", "הוה", "ידע", "מי", "בדקו", "לה", "מיא"]
def paragraph10 : List String := ["והא", "תניא", "(במדבר", "ה,", "לא)", "ונקה", "האיש", "מעון", "והאשה", "ההיא", "תשא", "את", "עונה", "בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו", "אין", "האיש", "מנוקה", "מעון", "אין", "המים", "בודקין", "את", "אשתו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev knewBefore (nealamForm alumaForm : Bool) := nealamForm && !alumaForm
abbrev watersTest (husbandClean suspected : Bool) := husbandClean && suspected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["מדלא", "כתיב", "והיא", "עלומה", "ממנו"]) ∧
    (knewBefore true false = true ∧ knewBefore true true = false ∧ knewBefore false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 51).take 8 = ["בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו"]) ∧
    (watersTest true true = true ∧ watersTest false s = false ∧ watersTest h false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ConcealedImpliesHeOnceKnew
