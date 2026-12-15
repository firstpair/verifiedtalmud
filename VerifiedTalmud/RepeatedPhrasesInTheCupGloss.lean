import VerifiedTalmud.Catalog
/-! 110a:8. Count the exact token in the Hebrew paragraph. This is a textual observation about the parallel construction. The heading resumes after an intervening clause. Compare the counts in the transmitted wording without drawing a medical conclusion. -/
namespace Talmud.RepeatedPhrasesInTheCupGloss
open Catalog

def words : List String := ["וכוס", "עקרין:", "מאי", "כוס", "עקרין", "אמר", "ר'", "יוחנן", "לייתי", "מתקל", "זוזא", "קומא", "אלכסנדריא", "ומתקל", "זוזא", "גביא", "גילא", "ומתקל", "זוזא", "כורכמא", "רישקא", "ולישחקינהו", "בהדי", "הדדי", "לזבה", "תלתא", "בחמרא", "ולא", "מיעקרא", "לירקונא", "תרין", "בשיכרא", "ומיעקר", "לזבה", "תלתא", "בחמרא", "ולא", "מיעקרא", "ואי", "לא", "לייתי", "תלתא"]

abbrev repeatedUnit := words.filter (fun w => w == "זוזא")
abbrev repeatedHeading := words.filter (fun w => w == "לזבה")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["מאי", "כוס", "עקרין", "אמר", "ר'", "יוחנן"] ∧
     (words.drop 9).take 4 = ["מתקל", "זוזא", "קומא", "אלכסנדריא"]) ∧
    (repeatedUnit.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["לזבה", "תלתא", "בחמרא", "ולא", "מיעקרא"]) ∧
    (repeatedHeading.length = 2 ∧ repeatedHeading.length + 1 = repeatedUnit.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedPhrasesInTheCupGloss
