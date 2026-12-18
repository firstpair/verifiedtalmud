import VerifiedTalmud.Catalog
/-! 20b:20–21. Grant the proposed objection that one author avoids two labels for one subject. With independent sources either identity or difference remains possible. The aligned reading expands the initials as Rabbi Eliezer. A model restricting the long-necked camel satisfies this report while leaving another animal unrestricted. -/
namespace Talmud.AnimalAndCamelAcrossTwoTeachings
open Catalog

def paragraph20 : List String := ["והתניא", "בהמה", "והתניא", "גמל"]
def paragraph21 : List String := ["מידי", "גבי", "הדדי", "תניא", "תנ\"ה", "ר\"א", "אוסר", "בגמל", "הואיל", "וצוארו", "ארוך"]

def words : List String := paragraph20 ++ paragraph21
abbrev compatible1375 (sameSource sameAnimal : Bool) := !(sameSource && sameAnimal)
abbrev restriction1375 (camel longNeck : Bool) := camel && longNeck

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 1 = ["ר\"א"]) else
  false

theorem textualCase (same : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["והתניא", "בהמה", "והתניא", "גמל"] ∧
     (words.drop 4).take 4 = ["מידי", "גבי", "הדדי", "תניא"]) ∧
    (compatible1375 false same = true ∧ (compatible1375 true same = true ↔ same = false)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["ר\"א", "אוסר", "בגמל", "הואיל", "וצוארו", "ארוך"]) ∧
    (restriction1375 true true = true ∧ restriction1375 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalAndCamelAcrossTwoTeachings
