import VerifiedTalmud.Catalog
/-! 12a:6–7. A true flag means they take a wage for the work. A true flag means one may do the work oneself. Instructing a gentile follows the same answer. -/
namespace Talmud.ContractWorkOnFestivalWeek
open Catalog

def paragraph6 : List String := ["רב", "חמא", "שרא", "להו", "לאבונגרי", "דבי", "ריש", "גלותא", "למיעבד", "להו", "עבידתא", "בחולא", "דמועדא", "אמר", "כיון", "דאגר", "לא", "קא", "שקלי", "שרשויי", "הוא", "דקא", "משרשו", "ליה", "ולית", "לן", "בה"]
def paragraph7 : List String := ["תנו", "רבנן", "מקבלין", "קיבולת", "במועד", "לעשותה", "לאחר", "המועד", "ובמועד", "אסור", "כללו", "של", "דבר", "כל", "שהוא", "עושה", "אומר", "לנכרי", "ועושה", "וכל", "שאינו", "עושה", "אינו", "אומר", "לנכרי", "ועושה", "תניא", "אידך", "מקבלין", "קיבולת", "במועד", "לעשותה", "לאחר", "המועד", "ובלבד", "שלא", "ימדוד", "ושלא", "ישקול", "ושלא", "ימנה", "כדרך", "שהוא", "עושה", "בחול"]

def words : List String := paragraph6 ++ paragraph7
abbrev permitted (wage : Bool) := !wage
abbrev mayTell (mayDo : Bool) := mayDo

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 0).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 14).take 5 = ["כיון", "דאגר", "לא", "קא", "שקלי"]) ∧
    (permitted w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 40).take 13 = ["כל", "שהוא", "עושה", "אומר", "לנכרי", "ועושה", "וכל", "שאינו", "עושה", "אינו", "אומר", "לנכרי", "ועושה"]) ∧
    (mayTell a ≠ mayTell b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ContractWorkOnFestivalWeek
