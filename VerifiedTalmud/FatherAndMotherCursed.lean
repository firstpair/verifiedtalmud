import VerifiedTalmud.Catalog
/-! 85b:8–9. The first flag is false when the verse does not say “together”. The derivation covers each parent alone. Only when the verse specifies “together”. -/
namespace Talmud.FatherAndMotherCursed
open Catalog

def paragraph8 : List String := ["דתניא", "(ויקרא", "כ,", "ב)", "איש", "איש", "מה", "ת\"ל", "איש", "איש", "לרבות", "בת", "טומטום", "ואנדרוגינוס", "אשר", "יקלל", "את", "אביו", "ואת", "אמו", "אין", "לי", "אלא", "אביו", "ואמו", "אביו", "שלא", "אמו", "אמו", "שלא", "אביו", "מניין", "ת\"ל", "אביו", "ואמו", "קלל", "אביו", "קלל", "אמו", "קלל", "דברי", "ר'", "יאשיה"]
def paragraph9 : List String := ["ר'", "יונתן", "אומר", "משמע", "שניהן", "כאחד", "ומשמע", "אחד", "ואחד", "בפני", "עצמו", "עד", "שיפרט", "לך", "הכתוב", "יחדיו"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (together father mother : Bool) := if together then father && mother else father || mother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 42).take 1 = ["יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 44).take 1 = ["יונתן"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 25).take 7 = ["אביו", "שלא", "אמו", "אמו", "שלא", "אביו", "מניין"]) ∧
    (liable false f m = false ↔ f = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 54).take 5 = ["עד", "שיפרט", "לך", "הכתוב", "יחדיו"]) ∧
    (liable t true false = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FatherAndMotherCursed
