import VerifiedTalmud.Catalog
/-! 13a:12–13. The first flag marks a fit priest, the second that he wears the service vestments (כלי שרת as the English renders it). From “sons of Aaron” Rabbi Akiva requires both for collection, as for anointing. The first flag marks that Rabbi Tarfon heard such a difference from his teachers, the second that Rabbi Akiva explains it. Rabbi Tarfon heard the difference though he could not explain it. -/
namespace Talmud.CollectionByAFitPriestInVestments
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "עקיבא", "מנין", "לקבלה", "שלא", "תהא", "[אלא]", "בכהן", "כשר", "ובכלי", "שרת", "נאמר", "כאן", "בני", "אהרן", "ונאמר", "להלן", "(במדבר", "ג,", "ג)", "אלה", "שמות", "בני", "אהרן", "הכהנים", "המשוחים", "מה", "להלן", "בכהן", "כשר", "ובכלי", "שרת", "אף", "כאן", "בכהן", "כשר", "ובכלי", "שרת"]
def paragraph13 : List String := ["אמר", "רבי", "טרפון", "אקפח", "את", "בניי", "אם", "לא", "שמעתי", "להבחין", "הפרש", "בין", "קבלה", "לזריקה", "ואין", "לי", "לפרש"]

def words : List String := paragraph12 ++ paragraph13
abbrev validCollection (fitPriest vestments : Bool) : Bool := fitPriest && vestments
abbrev distinguished (tarfonHeard akivaExplains : Bool) : Bool := tarfonHeard || akivaExplains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "עקיבא", "מנין"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 39).take 3 = ["אמר", "רבי", "טרפון"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 27).take 12 = ["מה", "להלן", "בכהן", "כשר", "ובכלי", "שרת", "אף", "כאן", "בכהן", "כשר", "ובכלי", "שרת"]) ∧
    (validCollection true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 48).take 8 = ["להבחין", "הפרש", "בין", "קבלה", "לזריקה", "ואין", "לי", "לפרש"]) ∧
    (distinguished true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CollectionByAFitPriestInVestments
