import VerifiedTalmud.Catalog
/-! 12b:3. “Her husband sustains it and her husband nullifies it”: only the husband. The flags mark Rabbi Yonatan’s view (here the Tanna) and the steward’s appointment. Rabbi Yonatan: everywhere a person’s agent is like himself, so the appointed steward nullifies. -/
namespace Talmud.StewardAndTheWifesVows
open Catalog

def words : List String := ["ולא", "ת\"ש", "האומר", "לאפוטרופוס", "שלו", "כל", "נדרים", "שתדור", "אשתי", "מכאן", "עד", "שאבוא", "ממקום", "פלוני", "הפר", "לה", "והפר", "לה", "יכול", "יהו", "מופרין", "ת\"ל", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפירנו", "דברי", "ר'", "יאשיה", "ור'", "יונתן", "אומר", "מצינו", "בכל", "מקום", "ששלוחו", "של", "אדם", "כמותו"]

abbrev stewardNullifies (yonatan appointed : Bool) : Bool := yonatan && appointed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 31).take 1 = ["יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 33).take 2 = ["יונתן", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 25).take 4 = ["אישה", "יקימנו", "ואישה", "יפירנו"]) ∧
    (stewardNullifies false true = false ∧ stewardNullifies false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 35).take 7 = ["מצינו", "בכל", "מקום", "ששלוחו", "של", "אדם", "כמותו"]) ∧
    (stewardNullifies true true = true ∧ stewardNullifies true false = false ∧ stewardNullifies y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.StewardAndTheWifesVows
