import VerifiedTalmud.Catalog
/-! 27a:1–2. On the wood. Unresolved. -/
namespace Talmud.OnTheWood
open Catalog

def paragraph1 : List String := ["דעל", "העצים", "כתיב"]
def paragraph2 : List String := ["כי", "תיבעי", "לך", "אליבא", "דמ\"ד", "על", "בסמוך", "מאי", "ה\"נ", "על", "בסמוך", "או", "דלמא", "על", "העצים", "דומיא", "דעל", "המזבח", "מה", "התם", "על", "ממש", "אף", "ה\"נ", "על", "ממש", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved3919 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["דעל", "העצים", "כתיב"]) ∧
    (resolved3919 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 9 = ["מה", "התם", "על", "ממש", "אף", "ה\"נ", "על", "ממש", "תיקו:"]) ∧
    (resolved3919 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnTheWood
