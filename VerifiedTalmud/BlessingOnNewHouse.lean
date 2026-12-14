import VerifiedTalmud.Catalog
/-! 59b:12–13. A true flag marks that others share in the benefit. For what is his alone he says the blessing for reaching the time. -/
namespace Talmud.BlessingOnNewHouse
open Catalog

def paragraph12 : List String := ["אית", "ליה", "ארעא", "הטוב", "והמטיב", "מברך", "והא", "(תנן)", "בנה", "בית", "חדש", "וקנה", "כלים", "חדשים", "אומר", "ברוך", "שהחיינו", "והגיענו", "לזמן", "הזה", "שלו", "ושל", "אחרים", "אומר", "הטוב", "והמטיב"]
def paragraph13 : List String := ["לא", "קשיא", "הא", "דאית", "ליה", "שותפות", "הא", "דלית", "ליה", "שותפות", "והתניא", "קצרו", "של", "דבר", "על", "שלו", "הוא", "אומר", "ברוך", "שהחיינו", "וקיימנו", "על", "שלו", "ועל", "של", "חבירו", "אומר", "ברוך", "הטוב", "והמטיב"]

def words : List String := paragraph12 ++ paragraph13
abbrev goodAndDoesGood (shared : Bool) := shared

theorem textualCase (s : Bool) :
    ((words.drop 28).take 8 = ["הא", "דאית", "ליה", "שותפות", "הא", "דלית", "ליה", "שותפות"]) ∧
    (goodAndDoesGood s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 40).take 16 = ["על", "שלו", "הוא", "אומר", "ברוך", "שהחיינו", "וקיימנו", "על", "שלו", "ועל", "של", "חבירו", "אומר", "ברוך", "הטוב", "והמטיב"]) ∧
    (goodAndDoesGood false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlessingOnNewHouse
