import VerifiedTalmud.Catalog
/-! 20a:9–10. The rival wife of an aylonit, as Rav Asi holds. Rafram bar Pappa (רפרם בר פפא) is left unnamed: the catalog has only plain Rafram (i)/(ii). The flags mark the first version and the rival of an aylonit. It excludes the rival of an aylonit, against Rav Asi. -/
namespace Talmud.RivalOfTheAylonitIncludedOrExcluded
open Catalog

def paragraph9 : List String := ["גמ׳", "כלל", "לאתויי", "מאי", "אמר", "רפרם", "בר", "פפא", "לאתויי", "צרת", "אילונית", "וכדרב", "אסי"]
def paragraph10 : List String := ["ואיכא", "דאמרי", "כל", "שאיסורה", "איסור", "ערוה", "הוא", "דאסירא", "צרתה", "הא", "לא", "איסורה", "איסור", "ערוה", "צרתה", "לא", "אסירא", "למעוטי", "מאי", "אמר", "רפרם", "למעוטי", "צרת", "אילונית", "ודלא", "כרב", "אסי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev covers (firstVersion aylonitRival : Bool) : Bool := aylonitRival && firstVersion

theorem textualCase  :
    ((words.drop 8).take 5 = ["לאתויי", "צרת", "אילונית", "וכדרב", "אסי"]) ∧
    (covers true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 34).take 5 = ["למעוטי", "צרת", "אילונית", "ודלא", "כרב"]) ∧
    (covers false true = false ∧ covers v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RivalOfTheAylonitIncludedOrExcluded
