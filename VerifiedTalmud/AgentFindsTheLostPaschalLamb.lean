import VerifiedTalmud.Catalog
/-! 98b:5–6. The first flag says the agent’s lamb was slaughtered first; the second that the order is known. He always eats from his own. With the order unknown the group eats from neither lamb, and theirs goes to be burned; they are exempt from the second Pesaḥ. -/
namespace Talmud.AgentFindsTheLostPaschalLamb
open Catalog

def paragraph5 : List String := ["מתני׳", "חבורה", "שאבד", "פסחה", "ואמרו", "לאחד", "צא", "ובקש", "ושחוט", "עלינו", "והלך", "ומצא", "ושחט", "והם", "לקחו", "ושחטו", "אם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו", "והם", "אוכלין", "עמו", "משלו", "ואם", "שלהן", "נשחט", "ראשון", "הם", "אוכלין", "משלהן", "והוא", "אוכל", "משלו"]
def paragraph6 : List String := ["ואם", "אינו", "ידוע", "איזה", "מהן", "נשחט", "ראשון", "או", "ששחטו", "שניהם", "כאחד", "הוא", "אוכל", "משלו", "והם", "אינם", "אוכלין", "עמו", "ושלהן", "יצא", "לבית", "השריפה", "ופטורין", "מלעשות", "פסח", "שני"]

def words : List String := paragraph5 ++ paragraph6
abbrev groupEatsWithHim (hisFirst orderKnown : Bool) := hisFirst && orderKnown
abbrev groupEatsOwn (hisFirst orderKnown : Bool) := !hisFirst && orderKnown

theorem textualCase (k : Bool) :
    ((words.drop 16).take 11 = ["אם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו", "והם", "אוכלין", "עמו", "משלו"]) ∧
    (groupEatsWithHim true k = k ∧ groupEatsOwn true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h : Bool) :
    ((words.drop 48).take 11 = ["הוא", "אוכל", "משלו", "והם", "אינם", "אוכלין", "עמו", "ושלהן", "יצא", "לבית", "השריפה"]) ∧
    (groupEatsWithHim h false = false ∧ groupEatsOwn h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AgentFindsTheLostPaschalLamb
