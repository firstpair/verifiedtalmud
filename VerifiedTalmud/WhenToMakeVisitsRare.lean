import VerifiedTalmud.Catalog
/-! 7a:16. In the baraita supporting Rabbi Levi, distinguish the offerings cited for welcomed visits. Excluding them leaves exactly the sin and guilt categories. Within the four kinds compare the two verse assignments. This concerns the occasion for an offering and imposes no numerical limit. -/
namespace Talmud.WhenToMakeVisitsRare
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "הוקר", "רגלך", "מבית", "רעך", "בחטאות", "ואשמות", "הכתוב", "מדבר", "אתה", "אומר", "בחטאות", "ואשמות", "או", "אינו", "אלא", "בעולות", "ושלמים", "כשהוא", "אומר", "אבוא", "ביתך", "בעולות", "אשלם", "לך", "נדרי", "הרי", "עולות", "ושלמים", "אמור", "הא", "מה", "אני", "מקיים", "הוקר", "רגלך", "מבית", "רעך", "בחטאות", "ואשמות", "הכתוב", "מדבר:"]

def context7ap15 : List String := ["כדרבי", "לוי", "דרבי", "לוי", "רמי", "כתיב", "הוקר", "רגלך", "מבית", "רעך", "וכתיב", "(תהלים", "סו,", "יג)", "אבא", "ביתך", "בעולות", "לא", "קשיא", "כאן", "בחטאות", "ואשמות", "כאן", "בעולות", "ושלמים"]
inductive Kind where
  | sin | guilt | burnt | peace
  deriving DecidableEq
def frequent (x : Kind) := x == .burnt || x == .peace
def rare (x : Kind) := x == .sin || x == .guilt
def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((context7ap15.drop 2).take 3 = ["דרבי", "לוי", "רמי"]) else
  false

theorem textualCase (x : Kind) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 3).take 4 = ["הוקר", "רגלך", "מבית", "רעך"] ∧
     (words.drop 15).take 5 = ["או", "אינו", "אלא", "בעולות", "ושלמים"] ∧
     (words.drop 22).take 6 = ["אבוא", "ביתך", "בעולות", "אשלם", "לך", "נדרי"]) ∧
    (frequent x = false ↔ x = .sin ∨ x = .guilt) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Kind) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 28).take 4 = ["הרי", "עולות", "ושלמים", "אמור"] ∧
     (words.drop 40).take 4 = ["בחטאות", "ואשמות", "הכתוב", "מדבר:"]) ∧
    ((frequent x || rare x) = true ∧ (frequent x && rare x) = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhenToMakeVisitsRare
