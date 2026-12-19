import VerifiedTalmud.Catalog
/-! 69a:23. For a bird later found to be a tereifa, isolate impurity through swallowing. Rabbi Meir’s analogy in 69b:3 lets proper pinching prevent this impurity. Model the dissent at 69b:1 by withholding the extension. Use an otherwise untreated carcass as the common baseline. The comparison says nothing about permission to eat. -/
namespace Talmud.PinchingAndCarcassImpurity
open Catalog

def words : List String := ["מתני׳", "מלק", "ונמצאת", "טריפה", "ר'", "מאיר", "אומר", "אינו", "מטמא", "בבית", "הבליעה"]

def context69ap23 : List String := ["מתני׳", "מלק", "ונמצאת", "טריפה", "ר'", "מאיר", "אומר", "אינו", "מטמא", "בבית", "הבליעה"]
def context69bp1 : List String := ["רבי", "יהודה", "אומר", "מטמא"]
def context69bp3 : List String := ["מה", "מצינו", "בשחיטתו", "שהיא", "מכשרתה", "לאכילה", "ומטהרת", "טריפתו", "מטומאתו", "אף", "מליקתו", "שהיא", "מכשרתו", "באכילה", "תטהר", "טריפתו", "מידי", "טומאתו"]
def impurity (extendsSlaughter proper swallowed : Bool) :=
  swallowed && !(proper && extendsSlaughter)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context69ap23.drop 4).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context69bp1.drop 0).take 4 = ["רבי", "יהודה", "אומר", "מטמא"]) else
  false

theorem textualCase (proper : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 3 = ["מלק", "ונמצאת", "טריפה"] ∧
     (words.drop 7).take 4 = ["אינו", "מטמא", "בבית", "הבליעה"]) ∧
    (((context69bp3.drop 9).take 9 = ["אף", "מליקתו", "שהיא", "מכשרתו", "באכילה", "תטהר", "טריפתו", "מידי", "טומאתו"]) ∧ (impurity true proper true = false ↔ proper = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases proper <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 3 = ["מלק", "ונמצאת", "טריפה"]) ∧
    (((context69bp3.drop 9).take 9 = ["אף", "מליקתו", "שהיא", "מכשרתו", "באכילה", "תטהר", "טריפתו", "מידי", "טומאתו"]) ∧ (impurity true p s ≠ impurity false p s ↔ p = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.PinchingAndCarcassImpurity
