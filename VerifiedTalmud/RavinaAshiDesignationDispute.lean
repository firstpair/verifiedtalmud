import VerifiedTalmud.Catalog
/-! 71b:4–5. The first flag takes Rabbi Yoḥanan’s view, the second says awareness of the second half olive-bulk came after an offering was designated. On this suggestion they disagree only before designation; after it Reish Lakish agrees that two offerings are due. It is reasonable that they disagree in both cases, before and after designation: otherwise each would have set the verse in the case where the other agrees. On this reading only the view decides the count. -/
namespace Talmud.RavinaAshiDesignationDispute
open Catalog

def paragraph4 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "דאיתידע", "ליה", "קודם", "הפרשה", "פליגי", "ובהא", "פליגי", "דמר", "סבר", "ידיעות", "מחלקות", "ומר", "סבר", "הפרשות", "מחלקות", "אבל", "לאחר", "הפרשה", "מודי", "ליה", "ריש", "לקיש", "לר'", "יוחנן", "דחייב", "שתים", "או", "דילמא", "דאיתידע", "ליה", "לאחר", "הפרשה", "פליגי", "ובהא", "פליגי", "דמר", "סבר", "הפרשות", "מחלקות", "ומר", "סבר", "כפרות", "מחלקות", "אבל", "קודם", "הפרשה", "מודי", "ליה", "ר'", "יוחנן", "לריש", "לקיש", "דאינו", "חייב", "אלא", "אחת", "או", "דילמא", "בין", "בזו", "ובין", "בזו", "מחלוקת"]
def paragraph5 : List String := ["א\"ל", "מסתברא", "בין", "בזו", "ובין", "בזו", "מחלוקת", "דאי", "סלקא", "דעתך", "קודם", "הפרשה", "פליגי", "אבל", "לאחר", "הפרשה", "מודה", "ליה", "ריש", "לקיש", "לר'", "יוחנן", "דחייב", "שתים", "אדמוקים", "ליה", "קרא", "לאחר", "כפרה", "לוקמיה", "לאחר", "הפרשה", "ואי", "אחר", "הפרשה", "פליגי", "אבל", "קודם", "הפרשה", "מודה", "ליה", "רבי", "יוחנן", "לריש", "לקיש", "דאינו", "חייב", "אלא", "אחת", "אדמוקי", "ליה", "קרא", "בכזית", "ומחצה", "לוקמיה", "קודם", "הפרשה"]

def words : List String := paragraph4 ++ paragraph5
abbrev offeringsFirstOption (yochananView designatedBefore : Bool) : Nat := if yochananView || designatedBefore then 2 else 1
abbrev offeringsAshi (yochananView designatedBefore : Bool) : Nat := if yochananView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["א\"ל", "רבינא", "לרב"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 3 = ["לרב", "אשי", "דאיתידע"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 4 = ["מודי", "ליה", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 3 = ["לר'", "יוחנן", "דחייב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 11 = ["אבל", "לאחר", "הפרשה", "מודי", "ליה", "ריש", "לקיש", "לר'", "יוחנן", "דחייב", "שתים"]) ∧
    (offeringsFirstOption true d = 2 ∧ offeringsFirstOption false false = 1 ∧ offeringsFirstOption false true = 2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 68).take 6 = ["מסתברא", "בין", "בזו", "ובין", "בזו", "מחלוקת"]) ∧
    (offeringsAshi true d = 2 ∧ offeringsAshi false d = 1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavinaAshiDesignationDispute
