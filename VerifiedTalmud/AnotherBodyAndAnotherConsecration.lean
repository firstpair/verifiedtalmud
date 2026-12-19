import VerifiedTalmud.Catalog
/-! 9b:1. After the first substitution, sanctity is transferred from the blemished animal to another. Atonement is obtained elsewhere and the replacement is assigned as a burnt offering. Under a test requiring both changes, changing the body alone never suffices. Two candidate rules agree on that denial but diverge when both animal and sacrificial category have changed. The continuation explicitly leaves the issue open. -/
namespace Talmud.AnotherBodyAndAnotherConsecration
open Catalog

def words : List String := ["והומם", "וחללו", "על", "אחר", "ונתכפר", "באשם", "אחר", "וניתק", "לעולה", "מהו", "שימיר", "בו"]

def context9ap21 : List String := ["בעי", "רבי", "אבין", "לדברי", "האומר", "אין", "ממירין", "וחוזרין", "וממירין", "הפריש", "אשם", "להתכפר", "בו", "והמיר", "בו"]
def context9bp4 : List String := ["ור'", "אבין", "חדא", "מגו", "חדא", "קמיבעיא", "ליה", "ואם", "תימצי", "לומר", "שני", "גופין", "וקדושה", "אחת", "לא", "משום", "דבההיא", "קדושה", "הא", "איתמר", "בה", "חדא", "זימנא", "שני", "גופין", "ושתי", "קדושות", "מהו", "תיקו"]
def renewed (bothSuffice differentBody differentKind : Bool) :=
  bothSuffice && differentBody && differentKind
def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((context9ap21.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 4 = ["והומם", "וחללו", "על", "אחר"] ∧
     (words.drop 7).take 2 = ["וניתק", "לעולה"]) ∧
    (((context9ap21.drop 5).take 4 = ["אין", "ממירין", "וחוזרין", "וממירין"]) ∧ (renewed p true false = false ∧ renewed p false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 9).take 3 = ["מהו", "שימיר", "בו"]) ∧
    (((context9ap21.drop 5).take 4 = ["אין", "ממירין", "וחוזרין", "וממירין"] ∧ (context9bp4.drop 23).take 6 = ["שני", "גופין", "ושתי", "קדושות", "מהו", "תיקו"]) ∧ (renewed true true false = renewed false true false ∧ renewed true true true ≠ renewed false true true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnotherBodyAndAnotherConsecration
