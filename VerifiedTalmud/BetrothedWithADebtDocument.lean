import VerifiedTalmud.Catalog
/-! 47b:10–11. The first flag says the ruling follows Rabbi Meir, the second that the betrothal is by a debt. Rabbi Meir says she is betrothed; the Rabbis say she is not. Only a debt under the Rabbis’ view fails; the Gemara explains the dispute as one between a debt with a document and an oral debt. -/
namespace Talmud.BetrothedWithADebtDocument
open Catalog

def paragraph10 : List String := ["נימא", "כתנאי", "התקדשי", "לי", "בשטר", "חוב", "או", "שהיה", "לו", "מלוה", "ביד", "אחרים", "והירשה", "עליהם", "ר\"מ", "אומר", "מקודשת", "וחכ\"א", "אינה", "מקודשת", "האי", "שטר", "חוב", "היכי", "דמי", "אילימא", "שטר", "חוב", "דאחרים", "היינו", "מלוה", "ביד", "אחרים", "אלא", "לאו", "שטר", "חוב", "דידה", "ובמקדש", "במלוה", "קמיפלגי"]
def paragraph11 : List String := ["לעולם", "שטר", "חוב", "דאחרים", "והכא", "במלוה", "בשטר", "ובמלוה", "על", "פה", "קא", "מיפלגי"]

def words : List String := paragraph10 ++ paragraph11
abbrev betrothed (meirView byDebt : Bool) : Bool := !byDebt || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["התקדשי", "לי", "בשטר", "חוב"]) ∧
    (betrothed true true = true ∧ betrothed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 46).take 7 = ["במלוה", "בשטר", "ובמלוה", "על", "פה", "קא", "מיפלגי"]) ∧
    (betrothed a b = false ↔ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BetrothedWithADebtDocument
