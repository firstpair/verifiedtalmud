import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49a:18–19. The flags mark an optional feast and a scholar who feasts often. Rabbi Yitzḥak says the one ends in exile. He ends up destroying his home, widowing his wife and orphaning his children; a scholar who does neither escapes these warnings. -/
namespace Talmud.OptionalFeastsLeadToExile
open Catalog

def paragraph18 : List String := ["אמר", "רבי", "יצחק", "כל", "הנהנה", "מסעודת", "הרשות", "לסוף", "גולה", "שנא'", "(עמוס", "ו,", "ד)", "ואוכלים", "כרים", "מצאן", "ועגלים", "מתוך", "מרבק", "וכתיב", "לכן", "עתה", "יגלו", "בראש", "גולים:"]
def paragraph19 : List String := ["ת\"ר", "כל", "ת\"ח", "המרבה", "סעודתו", "בכל", "מקום", "סוף", "מחריב", "את", "ביתו", "ומאלמן", "את", "אשתו", "ומייתם", "את", "גוזליו", "ותלמודו", "משתכח", "ממנו", "ומחלוקות", "רבות", "באות", "עליו", "ודבריו", "אינם", "נשמעים", "ומחלל", "שם", "שמים", "ושם", "רבו", "ושם", "אביו", "וגורם", "שם", "רע", "לו", "ולבניו", "ולבני", "בניו", "עד", "סוף", "כל", "הדורות"]

def words : List String := paragraph18 ++ paragraph19
abbrev ruinous (optionalFeast oftenFeasts : Bool) : Bool := optionalFeast || oftenFeasts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «amos» then decide ((paragraph18.drop 10).take 1 = ["(עמוס"]) else
  false

theorem textualCase (o : Bool) :
    (participant «amos» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 6 = ["כל", "הנהנה", "מסעודת", "הרשות", "לסוף", "גולה"]) ∧
    (ruinous true o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (participant «amos» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 32).take 4 = ["סוף", "מחריב", "את", "ביתו"]) ∧
    (ruinous f true = true ∧ ruinous false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OptionalFeastsLeadToExile
