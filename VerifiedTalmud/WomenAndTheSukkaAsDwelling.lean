import VerifiedTalmud.Catalog
/-! 28b:1. The flags mark that the commandment carries a punishment and that an exception applies. The verse equates them in every punishment unless excepted. The flags mark the analogy of the sukka to a dwelling of man and wife, and the halakha that exempts women. Without the halakha the analogy would obligate them. -/
namespace Talmud.WomenAndTheSukkaAsDwelling
open Catalog

def words : List String := ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה", "אמר", "אביי", "לעולם", "סוכה", "הלכתא", "ואיצטריך", "ס\"ד", "אמינא", "תשבו", "כעין", "תדורו", "מה", "דירה", "איש", "ואשתו", "אף", "סוכה", "איש", "ואשתו", "קמ\"ל"]

abbrev womanEqual (punishment exception : Bool) : Bool := punishment && !exception
abbrev womenObligated (dwellingAnalogy halakhaExempts : Bool) : Bool := dwellingAnalogy && !halakhaExempts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 4 = ["אמר", "אביי", "לעולם", "סוכה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשין", "שבתורה"]) ∧
    (womanEqual true false = true ∧ womanEqual p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 8 = ["מה", "דירה", "איש", "ואשתו", "אף", "סוכה", "איש", "ואשתו"]) ∧
    (womenObligated true false = true ∧ womenObligated d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WomenAndTheSukkaAsDwelling
