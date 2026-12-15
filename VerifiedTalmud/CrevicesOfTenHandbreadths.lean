import VerifiedTalmud.Catalog
/-! 102b:9–10. Crevices ten handbreadths deep or rocks ten handbreadths high are not measured with the field; smaller ones are. Fifty silver shekels for each area sown by a homer of barley seed. -/
namespace Talmud.CrevicesOfTenHandbreadths
open Catalog

def paragraph9 : List String := ["מתני׳", "האומר", "לחבירו", "בית", "כור", "עפר", "אני", "מוכר", "לך", "היו", "שם", "נקעים", "עמוקים", "עשרה", "טפחים", "או", "סלעים", "גבוהין", "י'", "טפחים", "אינן", "נמדדין", "עמה", "פחות", "מכאן", "נמדדין", "עמה", "ואם", "אמר", "לו", "כבית", "כור", "עפר", "אפילו", "היו", "שם", "נקעים", "עמוקים", "יותר", "מעשרה", "טפחים", "או", "סלעים", "גבוהין", "יותר", "מעשרה", "טפחים", "הרי", "אלו", "נמדדין", "עמה:"]
def paragraph10 : List String := ["גמ׳", "תנן", "התם", "המקדיש", "שדהו", "בשעת", "היובל", "נותן", "לו", "לבית", "זרע", "חומר", "שעורים", "חמשים", "שקל", "כסף", "היו", "שם", "נקעים", "עמוקים", "י'", "טפחים", "או", "סלעים", "גבוהין", "י'", "טפחים"]

def words : List String := paragraph9 ++ paragraph10
abbrev measured (height : Nat) : Bool := decide (height < 10)
abbrev redemption (homers : Nat) : Nat := 50 * homers

theorem textualCase  :
    ((words.drop 9).take 6 = ["היו", "שם", "נקעים", "עמוקים", "עשרה", "טפחים"]) ∧
    (measured 10 = false ∧ measured 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    ((words.drop 58).take 9 = ["נותן", "לו", "לבית", "זרע", "חומר", "שעורים", "חמשים", "שקל", "כסף"]) ∧
    (redemption h = 50 * h) := by
  refine ⟨by decide, ?_⟩
  unfold redemption
  omega

end Talmud.CrevicesOfTenHandbreadths
