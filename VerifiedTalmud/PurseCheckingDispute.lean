import VerifiedTalmud.Catalog
/-! 118b:10–11. A true flag encodes Rabbi Yitzḥak’s premise that a person keeps checking his purse. Each flag records whether an opinion accepts Rabbi Yitzḥak’s premise. Both are assumed to agree that counting discharges the thief. -/
namespace Talmud.PurseCheckingDispute
open Catalog

def paragraph10 : List String := ["סברוה", "דכ\"ע", "אית", "להו", "דר'", "יצחק", "דאמר", "אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה", "ושעה", "מאי", "לאו", "בהא", "קמיפלגי", "דמ\"ד", "יצא", "סבר", "מנין", "פוטר", "ומאן", "דאמר", "לא", "יצא", "סבר", "מנין", "אינו", "פוטר"]
def paragraph11 : List String := ["אמרי", "אי", "סבירא", "לן", "כר'", "יצחק", "כ\"ע", "לא", "פליגי", "דמנין", "פוטר", "אלא", "בדרבי", "יצחק", "קמיפלגי", "מר", "אית", "ליה", "דר'", "יצחק", "ומר", "לית", "ליה", "דר'", "יצחק"]

def words : List String := paragraph10 ++ paragraph11
abbrev aware (checksPurse : Bool) := checksPurse
abbrev discharged (acceptsYitzhak : Bool) := acceptsYitzhak

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 1 = ["יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 7 = ["אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה", "ושעה"]) ∧
    (aware c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 46).take 10 = ["מר", "אית", "ליה", "דר'", "יצחק", "ומר", "לית", "ליה", "דר'", "יצחק"]) ∧
    (discharged a ≠ discharged b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PurseCheckingDispute
