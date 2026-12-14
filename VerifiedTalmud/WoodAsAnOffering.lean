import VerifiedTalmud.Catalog
/-! 20b:2–3. Count the two logs one by one. Count salt and bringing near, which apply because he classes wood as a meal offering. -/
namespace Talmud.WoodAsAnOffering
open Catalog

def paragraph2 : List String := ["אמר", "מר", "שומע", "אני", "אפילו", "עצים", "ודם", "שנקראו", "קרבן", "מאן", "שמעת", "ליה", "דאמר", "עצים", "איקרי", "קרבן", "רבי", "לרבי", "מבעיא", "בעו", "מלח"]
def paragraph3 : List String := ["דתניא", "קרבן", "(מנחה)", "מלמד", "שמתנדבין", "עצים", "וכמה", "שני", "גזרין", "וכן", "הוא", "אומר", "(נחמיה", "י,", "לה)", "והגורלות", "הפלנו", "על", "קרבן", "העצים", "רבי", "אמר", "עצים", "קרבן", "מנחה", "הן", "וטעונין", "מלח", "וטעונין", "הגשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev requirements (woodIsOffering : Bool) : Nat := if woodIsOffering then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 41).take 3 = ["רבי", "אמר", "עצים"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 3 = ["וכמה", "שני", "גזרין"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 43).take 8 = ["עצים", "קרבן", "מנחה", "הן", "וטעונין", "מלח", "וטעונין", "הגשה"]) ∧
    (requirements true = 2 ∧ requirements false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoodAsAnOffering
