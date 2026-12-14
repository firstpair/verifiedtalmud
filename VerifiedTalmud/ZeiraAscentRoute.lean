import VerifiedTalmud.Catalog
/-! 110b:25. Fix Zeira’s intended destination. Rav Yehuda’s objection as quoted singles out departure from Babylonia. Within a two-region model, reversing a trip changes the objection exactly when the endpoints are in different regions. -/
namespace Talmud.ZeiraAscentRoute
open Catalog

def words : List String := ["ר'", "זירא", "הוה", "קמשתמיט", "מיניה", "דרב", "יהודה", "דבעא", "למיסק", "לארץ", "ישראל", "דאמר", "רב", "יהודה", "כל", "העולה", "מבבל", "לארץ", "ישראל", "עובר", "בעשה", "שנאמר"]

abbrev disputedAscent (fromBabylonia toIsrael : Bool) := fromBabylonia && toIsrael

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 6 = ["זירא", "הוה", "קמשתמיט", "מיניה", "דרב", "יהודה"] ∧
     (words.drop 7).take 4 = ["דבעא", "למיסק", "לארץ", "ישראל"]) ∧
    (disputedAscent b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 7 = ["כל", "העולה", "מבבל", "לארץ", "ישראל", "עובר", "בעשה"]) ∧
    (disputedAscent b i ≠ disputedAscent (!i) (!b) ↔ b = i) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

end Talmud.ZeiraAscentRoute
