import VerifiedTalmud.Catalog
/-! 17a:6–8. The first flag marks a substitution as opposed to ordinary consecration, the second a slip of the tongue; in the first version a substitution is sanctified even in error and consecration is not. The first flag marks a substitution, the second saying “let this leave and that enter”; one is flogged for it in a substitution but not with consecrated animals. -/
namespace Talmud.MistakenWordsInSubstitution
open Catalog

def paragraph6 : List String := ["ר\"ל", "ור'", "יוחנן", "אמרי", "כסבור", "לומר", "תמורת", "עולה", "ואמר", "תמורת", "שלמים", "לישנא", "אחרינא", "גבי", "תמורת", "שלמים", "קדיש", "גבי", "קדשים", "לא", "קדיש"]
def paragraph7 : List String := ["ל\"א", "כסבור", "לומר", "שחור", "ואמר", "לבן", "גבי", "תמורה", "לקי", "גבי", "קדשים", "לא", "לקי"]
def paragraph8 : List String := ["ר'", "יוחנן", "אמר", "באומר", "תצא", "זו", "ותיכנס", "זו", "גבי", "קדשים", "(באומר)", "שנולד", "בהם", "מום", "נאכלין", "בלא", "פדיון", "לא", "לקי", "גבי", "תמורה", "לקי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sanctifiedByError (isSubstitution misspoke : Bool) := isSubstitution || !misspoke
abbrev lashed (isSubstitution exchanged : Bool) := isSubstitution && exchanged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ר\"ל", "ור'"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["יוחנן", "אמרי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["כסבור", "לומר", "תמורת", "עולה", "ואמר", "תמורת", "שלמים"]) ∧
    (sanctifiedByError true true = true ∧ sanctifiedByError false true = false ∧ sanctifiedByError s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["גבי", "תמורה", "לקי"]) ∧
    (lashed true true = true ∧ lashed false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MistakenWordsInSubstitution
