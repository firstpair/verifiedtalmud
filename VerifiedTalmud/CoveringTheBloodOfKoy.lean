import VerifiedTalmud.Catalog
/-! 83b:3–4. Kinds: 0 a domestic animal, 1 a wild animal, 2 a bird, 3 a koy. The blood of non-sacred wild animals and birds is covered, and of a koy out of doubt; never of sacrificial animals or of domestic animals. Covering a koy’s blood is not certainly a mitzva, so it is not slaughtered on a Festival, and if slaughtered its blood is not covered. A wild animal or bird may be slaughtered and covered. -/
namespace Talmud.CoveringTheBloodOfKoy
open Catalog

def paragraph3 : List String := ["מתני׳", "כסוי", "הדם", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "אבל", "לא", "במוקדשין", "ונוהג", "בחיה", "ובעוף", "במזומן", "ובשאינו", "מזומן", "ונוהג", "בכוי", "מפני", "שהוא", "ספק"]
def paragraph4 : List String := ["ואין", "שוחטין", "אותו", "בי\"ט", "ואם", "שחטו", "אין", "מכסין", "את", "דמו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustCover (sacred : Bool) (kind : Nat) : Bool := !sacred && kind != 0
abbrev slaughterOnFestival (kind : Nat) : Bool := kind == 1 || kind == 2

theorem textualCase  :
    ((words.drop 1).take 6 = ["כסוי", "הדם", "נוהג", "בארץ", "ובחוצה", "לארץ"]) ∧
    (mustCover false 1 = true ∧ mustCover false 2 = true ∧ mustCover false 3 = true ∧ mustCover true 1 = false ∧ mustCover false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["ואם", "שחטו", "אין", "מכסין", "את"]) ∧
    (slaughterOnFestival 3 = false ∧ slaughterOnFestival 1 = true ∧ slaughterOnFestival 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoveringTheBloodOfKoy
