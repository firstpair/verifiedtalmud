import VerifiedTalmud.Catalog
/-! 38b:8–9. A true flag means the two days are two separate sanctities, the view on which Rav Ḥisda bases his question. Compare the model behind each ruling. The contradiction Rav Ḥisda raises arises exactly when they differ. -/
namespace Talmud.TwoSanctitiesCarryOver
open Catalog

def paragraph8 : List String := ["כי", "נח", "נפשיה", "דרב", "הונא", "עייל", "רב", "חסדא", "למירמא", "דרב", "אדרב", "מי", "אמר", "רב", "הלכה", "כד'", "זקנים", "ואליבא", "דר\"א", "דאמר", "שתי", "קדושות", "הן"]
def paragraph9 : List String := ["והא", "איתמר", "שבת", "ויו\"ט", "רב", "אמר", "נולדה", "בזה", "אסורה", "בזה"]

def words : List String := paragraph8 ++ paragraph9
abbrev carries (two : Bool) := !two

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["דרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["מי", "אמר", "רב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 3 = ["שתי", "קדושות", "הן"]) ∧
    (carries t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["נולדה", "בזה", "אסורה", "בזה"]) ∧
    (carries a ≠ carries b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoSanctitiesCarryOver
