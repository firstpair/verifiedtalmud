import VerifiedTalmud.Catalog
/-! 91a:14–16. Treat both blessings as present. Track the scope of the analogy to offerings already slaughtered. Assume Musaf remains due. The first coordinate records readiness of the more frequent afternoon prayer. -/
namespace Talmud.JointReadinessAtKiddushAndPrayer
open Catalog

def paragraph14 : List String := ["ת\"ש", "ד\"א", "ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה", "ותדיר", "ושאינו", "תדיר", "תדיר", "קודם"]
def paragraph15 : List String := ["ה\"נ", "דכיון", "דאתיין", "כמאן", "דשחיטי", "תרוייהו", "דמי"]
def paragraph16 : List String := ["ת\"ש", "דא\"ר", "יוחנן", "הלכה", "מתפלל", "אדם", "של", "מנחה", "ואח\"כ", "של", "מוספין", "ה\"נ", "כיון", "דמטי", "זמן", "תפלת", "מנחה", "כמאן", "דשחיטי", "תרוייהו", "דמי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev frequencyDecides (frequentReady otherReady : Bool) := frequentReady && otherReady
abbrev oneReady (frequentReady otherReady : Bool) := !frequentReady && otherReady

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה"] ∧
     (words.drop 14).take 7 = ["ה\"נ", "דכיון", "דאתיין", "כמאן", "דשחיטי", "תרוייהו", "דמי"]) ∧
    (frequencyDecides true true = true ∧ oneReady true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 9 = ["יוחנן", "הלכה", "מתפלל", "אדם", "של", "מנחה", "ואח\"כ", "של", "מוספין"] ∧
     (words.drop 33).take 5 = ["כיון", "דמטי", "זמן", "תפלת", "מנחה"]) ∧
    (frequencyDecides t true = t ∧ oneReady t true = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JointReadinessAtKiddushAndPrayer
