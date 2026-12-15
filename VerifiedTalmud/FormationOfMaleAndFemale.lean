import VerifiedTalmud.Catalog
/-! 30b:4–5. The flags mark a female embryo and Rabbi Yishmael’s view; the number is the day by which formation is complete. Just as the Torah’s days of impurity and purity for a male total forty, and for a female eighty, so formation ends on day 41 for a male and day 81 for a female. They say formation is not learned from impurity, and hold that male and female alike are formed by day 41. -/
namespace Talmud.FormationOfMaleAndFemale
open Catalog

def paragraph4 : List String := ["רבי", "ישמעאל", "אומר", "יום", "מ\"א", "תשב", "לזכר", "ולנדה", "כו'", "תניא", "רבי", "ישמעאל", "אומר", "טימא", "וטיהר", "בזכר", "וטימא", "וטיהר", "בנקבה"]
def paragraph5 : List String := ["מה", "כשטימא", "וטיהר", "בזכר", "יצירתו", "כיוצא", "בו", "אף", "כשטימא", "וטיהר", "בנקבה", "יצירתה", "כיוצא", "בה", "אמרו", "לו", "אין", "למדין", "יצירה", "מטומאה"]

def words : List String := paragraph4 ++ paragraph5
abbrev formationDay (female rYishmaelsView : Bool) : Nat := if female && rYishmaelsView then 81 else 41

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 4 = ["רבי", "ישמעאל", "אומר", "טימא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 6 = ["טימא", "וטיהר", "בזכר", "וטימא", "וטיהר", "בנקבה"]) ∧
    (formationDay false v = 41 ∧ formationDay true true = 81) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 4 = ["אין", "למדין", "יצירה", "מטומאה"]) ∧
    (formationDay true false = 41 ∧ formationDay true false ≠ formationDay true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FormationOfMaleAndFemale
