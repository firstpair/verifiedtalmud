import VerifiedTalmud.Catalog
/-! 6b:10–11. The first flag says the sprinkling was proper, the second that the ruling follows Rabbi Eliezer. For him only proper sprinkling removes the meat from misuse. That even improper sprinkling brings sacrificial parts into misuse; Rabbi Akiva’s view makes the sprinkling effective regardless (the second flag false). -/
namespace Talmud.ProperAndImproperSprinkling
open Catalog

def paragraph10 : List String := ["צריכי", "דאי", "איתמר", "בקדשי", "קדשים", "הוה", "אמינא", "בהא", "קא", "אמר", "ר'", "אליעזר", "מועלין", "בו", "משום", "דזריקה", "כתיקנה", "מפקא", "מידי", "מעילה", "שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה"]
def paragraph11 : List String := ["אבל", "לאיתויי", "לידי", "מעילה", "מודי", "לר\"ע", "דאפילו", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]

def words : List String := paragraph10 ++ paragraph11
abbrev sprinklingTakesEffect (proper eliezerView : Bool) : Bool := proper || !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 4 = ["קא", "אמר", "ר'", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 31).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 5 = ["דזריקה", "כתיקנה", "מפקא", "מידי", "מעילה"]) ∧
    (sprinklingTakesEffect false true = false ∧ sprinklingTakesEffect true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 6 = ["דאפילו", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]) ∧
    (sprinklingTakesEffect false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ProperAndImproperSprinkling
