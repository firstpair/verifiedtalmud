import VerifiedTalmud.Catalog
/-! 7b:5–6. A positive command was already derived. The word lemor adds a prohibition. Bar Kappara reads it as “a no was said about these matters”. The house of Rabbi offers a second reading. Either one yields a prohibition. -/
namespace Talmud.LemorTeachesAProhibition
open Catalog

def paragraph5 : List String := ["ומנין", "אף", "בלא", "תעשה", "שנאמר", "(ויקרא", "כב,", "א)", "וידבר", "ה'", "אל", "משה", "לאמר", "לימד", "על", "הפרשה", "שהיא", "בלאו", "דברי", "ר'", "יהודה"]
def paragraph6 : List String := ["א\"ל", "רבי", "לבר", "קפרא", "מאי", "משמע", "א\"ל", "דכתיב", "לאמר", "לא", "נאמר", "בדברים", "בי", "רבי", "אמרי", "(לא)", "אמור"]

def words : List String := paragraph5 ++ paragraph6
abbrev counts (positiveCommand prohibition : Bool) : Nat := (if positiveCommand then 1 else 0) + (if prohibition then 1 else 0)
abbrev readAsNo (barKapparaReading houseOfRabbiReading : Bool) := barKapparaReading || houseOfRabbiReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["רבי", "לבר", "קפרא"]) else
  if p = «bar-kappara» then decide ((words.drop 23).take 3 = ["לבר", "קפרא", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 13).take 5 = ["לימד", "על", "הפרשה", "שהיא", "בלאו"]) ∧
    (counts true false = 1 ∧ counts true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 30).take 3 = ["לא", "נאמר", "בדברים"]) ∧
    (readAsNo a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LemorTeachesAProhibition
