import VerifiedTalmud.Catalog
/-! 4b:8–9. The first flag says he was awake at that moment, the second that cursing is proper conduct. Rabbi Yehoshua ben Levi fell asleep when the hour came. It is not proper conduct to curse even the wicked, for God’s mercy is on all His works. -/
namespace Talmud.RoosterAtTheHourOfAnger
open Catalog

def paragraph8 : List String := ["רבי", "יהושע", "בן", "לוי", "הוה", "מצער", "ליה", "ההוא", "מינא", "[בקראי", "יומא", "חד]", "נקט", "תרנגולא", "[ואוקמיה", "בין", "כרעיה", "דערסא]", "ועיין", "ביה", "סבר", "כי", "מטא", "ההיא", "שעתא", "אלטייה", "כי", "מטא", "ההיא", "שעתא", "נימנם"]
def paragraph9 : List String := ["אמר", "שמע", "מינה", "לאו", "אורח", "ארעא", "למיעבד", "הכי", "[ורחמיו", "על", "כל", "מעשיו", "כתיב]", "וכתיב", "(משלי", "יז,", "כו)", "גם", "ענוש", "לצדיק", "לא", "טוב"]

def words : List String := paragraph8 ++ paragraph9
abbrev curseFulfilled (awake properConduct : Bool) : Bool := awake && properConduct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 5 = ["כי", "מטא", "ההיא", "שעתא", "נימנם"]) ∧
    (curseFulfilled false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 34).take 5 = ["לאו", "אורח", "ארעא", "למיעבד", "הכי"]) ∧
    (curseFulfilled a false = false ∧ curseFulfilled true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RoosterAtTheHourOfAnger
