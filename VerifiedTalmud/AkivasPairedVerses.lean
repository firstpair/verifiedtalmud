import VerifiedTalmud.Catalog
/-! 49a:7–9. Both readings limit the force of the two verses. Only the treatment of related cases is in doubt. Treat later firstborn redemption as related to wilderness redemption for this proposed analogy. Leave the status of day thirty unresolved. -/
namespace Talmud.AkivasPairedVerses
open Catalog

def paragraph7 : List String := ["ור\"ע", "מספקא", "ליה", "מדאיצטריך", "למכתב", "ומעלה", "גבי", "ערכין", "ולא", "גמרי", "ממדבר", "הוו", "להו", "שני", "כתובים", "הבאים", "כאחד"]
def paragraph8 : List String := ["וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]
def paragraph9 : List String := ["או", "דלמא", "כי", "אין", "מלמדין", "לעלמא", "אבל", "לגופייהו", "מלמדין", "ומשום", "הכי", "מספקינן", "ליה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev carries (allowRelated related : Bool) := allowRelated && related

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["ור\"ע", "מספקא", "ליה"] ∧
     (words.drop 17).take 7 = ["וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]) ∧
    (carries a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 8 = ["לעלמא", "אבל", "לגופייהו", "מלמדין", "ומשום", "הכי", "מספקינן", "ליה"]) ∧
    (carries true r ≠ carries false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AkivasPairedVerses
