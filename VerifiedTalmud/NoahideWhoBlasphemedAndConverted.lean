import VerifiedTalmud.Catalog
/-! 71b:6–7. Rabbi Ḥanina: his law and his death penalty have changed. The first flag marks a final verdict, the second a change of status before it; Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. If he fled before his verdict and then became a different man in status he is exempt; after the verdict he is liable whatever changed. The flag marks the change. -/
namespace Talmud.NoahideWhoBlasphemedAndConverted
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "ר'", "חנינא", "בן", "נח", "שבירך", "את", "השם", "ואחר", "כך", "נתגייר", "פטור", "הואיל", "ונשתנה", "דינו", "(נשתנה)", "מיתתו"]
def paragraph7 : List String := ["נימא", "מסייעא", "ליה", "ברח", "עד", "שלא", "נגמר", "דינו", "ואח\"כ", "הקיף", "זקן", "התחתון", "פטור", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "הואיל", "ואישתני", "אישתני"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable (verdictFinal statusChanged : Bool) : Bool := verdictFinal || !statusChanged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 13).take 3 = ["הואיל", "ונשתנה", "דינו"]) ∧
    (liable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 10 = ["ברח", "עד", "שלא", "נגמר", "דינו", "ואח\"כ", "הקיף", "זקן", "התחתון", "פטור"]) ∧
    (liable true s = true ∧ liable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoahideWhoBlasphemedAndConverted
