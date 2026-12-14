import VerifiedTalmud.Catalog
/-! 80b:12. A true flag denotes the outside and a false flag the inside. The resolution assigns one statement to the moist kind and the other to the dry kind. -/
namespace Talmud.BoilsMoistAndDry
open Catalog

def words : List String := ["לא", "קשיא", "כאן", "בלח", "כאן", "ביבש", "דאמר", "רבי", "יהושע", "בן", "לוי", "שחין", "שהביא", "הקב\"ה", "על", "המצרים", "לח", "מבחוץ", "ויבש", "מבפנים", "שנאמר", "(שמות", "ט,", "י)", "ויהי", "שחין", "אבעבועות", "פורח", "באדם", "ובבהמה"]

abbrev moist (outside : Bool) := outside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 4 = ["לח", "מבחוץ", "ויבש", "מבפנים"]) ∧
    (moist o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 4 = ["כאן", "בלח", "כאן", "ביבש"]) ∧
    (moist a ≠ moist b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BoilsMoistAndDry
