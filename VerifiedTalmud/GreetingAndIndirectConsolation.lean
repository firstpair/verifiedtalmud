import VerifiedTalmud.Catalog
/-! 21b:14–17. The longer period concerns a parent. Use separate tests for thirty days and twelve months, assuming the former lies inside the latter. Rabbi Meir’s comparison to reopening an injury concerns resuming ordinary consolation too late. The pair records permission to greet and permission to console in the indicated manner. The clarification allows indirect consolation beyond either period even though ordinary consolation has ended. -/
namespace Talmud.GreetingAndIndirectConsolation
open Catalog

def paragraph14 : List String := ["ורמינהו", "המוצא", "את", "חברו", "אבל", "בתוך", "י\"ב", "חדש", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו", "לאחר", "י\"ב", "חדש", "שואל", "בשלומו", "ואינו", "מדבר", "עמו", "תנחומין", "אבל", "מדבר", "עמו", "מן", "הצד"]
def paragraph15 : List String := ["א\"ר", "מאיר", "המוצא", "את", "חברו", "אבל", "לאחר", "י\"ב", "חדש", "ומדבר", "עמו", "תנחומין", "למה", "הוא", "דומה", "לאדם", "שנשברה", "רגלו", "וחיתה", "מצאו", "רופא", "ואמר", "לו", "כלך", "אצלי", "שאני", "שוברה", "וארפאנה", "כדי", "שתדע", "שסממנין", "שלי", "יפין"]
def paragraph16 : List String := ["לא", "קשיא", "הא", "באביו", "ואמו", "הא", "בשאר", "קרובים"]
def paragraph17 : List String := ["התם", "נמי", "ידבר", "עמו", "תנחומין", "מן", "הצד", "אין", "ה\"נ", "ומאי", "אינו", "מדבר", "עמו", "תנחומין", "כדרכו", "אבל", "מדבר", "עמו", "מן", "הצד"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context21bp15 : List String := ["א\"ר", "מאיר", "המוצא", "את", "חברו", "אבל", "לאחר", "י\"ב", "חדש", "ומדבר", "עמו", "תנחומין", "למה", "הוא", "דומה", "לאדם", "שנשברה", "רגלו", "וחיתה", "מצאו", "רופא", "ואמר", "לו", "כלך", "אצלי", "שאני", "שוברה", "וארפאנה", "כדי", "שתדע", "שסממנין", "שלי", "יפין"]
def context21bp9 : List String := ["ורמינהו", "המוצא", "את", "חבירו", "אבל", "בתוך", "ל'", "יום", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו", "לאחר", "ל'", "יום", "שואל", "בשלומו", "ואינו", "מדבר", "עמו", "תנחומין"]
def stillWithin (parent withinYear withinMonth : Bool) := if parent then withinYear else withinMonth
def conversation (withinPeriod indirect : Bool) := (!withinPeriod, withinPeriod || indirect)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context21bp15.drop 0).take 2 = ["א\"ר", "מאיר"]) else
  false

theorem textualCase (m y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 9 = ["בתוך", "י\"ב", "חדש", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו"] ∧
     (words.drop 14).take 5 = ["לאחר", "י\"ב", "חדש", "שואל", "בשלומו"] ∧
     (words.drop 56).take 5 = ["כדי", "שתדע", "שסממנין", "שלי", "יפין"] ∧
     (words.drop 63).take 6 = ["הא", "באביו", "ואמו", "הא", "בשאר", "קרובים"]) ∧
    (((context21bp9.drop 5).take 9 = ["בתוך", "ל'", "יום", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו"]) ∧ ((m = true → y = true) → (stillWithin true y m ≠ stillWithin false y m ↔ y = true ∧ m = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

theorem consequence (active indirect : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 71).take 5 = ["ידבר", "עמו", "תנחומין", "מן", "הצד"] ∧
     (words.drop 78).take 11 = ["ומאי", "אינו", "מדבר", "עמו", "תנחומין", "כדרכו", "אבל", "מדבר", "עמו", "מן", "הצד"]) ∧
    (((context21bp9.drop 5).take 9 = ["בתוך", "ל'", "יום", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו"]) ∧ (conversation active indirect = (true,true) ↔ active = false ∧ indirect = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases active <;> cases indirect <;> decide

end Talmud.GreetingAndIndirectConsolation
