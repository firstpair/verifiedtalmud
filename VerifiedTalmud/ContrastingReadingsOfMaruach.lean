import VerifiedTalmud.Catalog
/-! 44b:14. Rabbi Yishmael, Rabbi Akiva and Rabbi Ḥanina ben Antigonos read the expression through dissolution, air and dark appearance respectively. In a comparison of these criteria, unanimous inclusion requires all three features. The two later readings agree in classification exactly when the air and appearance tests agree, whatever the result of the first test. The predicates are textual criteria only. -/
namespace Talmud.ContrastingReadingsOfMaruach
open Catalog

def words : List String := ["מתני׳", "אין", "לו", "ביצים", "או", "אין", "לו", "אלא", "ביצה", "אחת", "הרי", "זה", "(ויקרא", "כא,", "כ)", "מרוח", "אשך", "האמור", "בתורה", "רבי", "ישמעאל", "אומר", "כל", "שנימוחו", "אשכיו", "ר\"ע", "אומר", "כל", "שרוח", "באשכיו", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "כל", "שמראיו", "חשוכין:"]

def readings (dissolved air dark : Bool) := (dissolved, air, dark)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["ר\"ע"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 30).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (d a k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 22).take 3 = ["כל", "שנימוחו", "אשכיו"] ∧
     (words.drop 27).take 3 = ["כל", "שרוח", "באשכיו"] ∧
     (words.drop 35).take 3 = ["כל", "שמראיו", "חשוכין:"]) ∧
    (readings d a k = (true,true,true) ↔ d = true ∧ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> cases k <;> decide

theorem consequence (d a k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 25).take 5 = ["ר\"ע", "אומר", "כל", "שרוח", "באשכיו"] ∧
     (words.drop 30).take 8 = ["רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "כל", "שמראיו", "חשוכין:"]) ∧
    ((readings d a k).2.1 = (readings d a k).2.2 ↔ a = k) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> cases k <;> decide

end Talmud.ContrastingReadingsOfMaruach
