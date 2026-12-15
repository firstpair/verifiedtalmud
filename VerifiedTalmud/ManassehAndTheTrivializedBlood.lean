import VerifiedTalmud.Catalog
/-! 23b:2–3. The first flag marks that bloodshed had become trivial to them, the second that purity of vessels had become more stringent. The dilemma is which of the two made purity weigh more than bloodshed. Citing “Manasseh shed innocent blood” shows that bloodshed had become trivial while purity of vessels kept its weight; the first flag alone explains the incident. Manasseh is the king of Judah of 2 Kings 21:16. -/
namespace Talmud.ManassehAndTheTrivializedBlood
open Catalog

def paragraph2 : List String := ["בא", "אביו", "של", "תינוק", "ומצאו", "כשהוא", "מפרפר", "אמר", "הרי", "הוא", "כפרתכם", "ועדיין", "בני", "קיים", "[כו']", "ללמדך", "שקשה", "עליהם", "טהרת", "כלים", "יותר", "משפיכות", "דמים", "איבעיא", "להו", "שפיכות", "דמים", "הוא", "דזל", "אבל", "טהרת", "כלים", "כדקיימא", "קיימא", "או", "דילמא", "שפיכות", "דמים", "כדקיימא", "קיימא", "אבל", "טהרת", "כלים", "היא", "דחמירא"]
def paragraph3 : List String := ["ת\"ש", "מדקא", "נסיב", "לה", "תלמודא", "וגם", "דם", "נקי", "שפך", "מנשה", "שמע", "מינה", "שפיכות", "דמים", "הוא", "דזל", "וטהרת", "כלים", "כדקיימא", "קיימא"]

def words : List String := paragraph2 ++ paragraph3
abbrev purityOverBlood (bloodTrivialized purityStringent : Bool) : Bool := bloodTrivialized || purityStringent

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 54).take 1 = ["מנשה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 16).take 7 = ["שקשה", "עליהם", "טהרת", "כלים", "יותר", "משפיכות", "דמים"]) ∧
    (purityOverBlood false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 57).take 8 = ["שפיכות", "דמים", "הוא", "דזל", "וטהרת", "כלים", "כדקיימא", "קיימא"]) ∧
    (purityOverBlood true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ManassehAndTheTrivializedBlood
