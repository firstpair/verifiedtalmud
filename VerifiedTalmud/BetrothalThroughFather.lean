import VerifiedTalmud.Catalog
/-! 44a:9–10. A true flag means the father or his agent acts. A false flag means she or her agent acts. The attribution to Rabbi Yehuda is challenged in the continuation. This model records only the inference drawn from the wording. -/
namespace Talmud.BetrothalThroughFather
open Catalog

def paragraph9 : List String := ["תנן", "האיש", "מקדש", "את", "בתו", "כשהיא", "נערה", "בו", "ובשלוחו", "בו", "ובשלוחו", "אין", "בה", "ובשלוחה", "לא", "תיובתא", "דר\"ל", "אמר", "לך", "ר\"ל", "הא", "נמי", "רבי", "יהודה", "היא"]
def paragraph10 : List String := ["ומי", "מצית", "מוקמת", "לה", "כרבי", "יהודה", "והקתני", "סיפא", "האומר", "לאשה", "התקדשי", "לי", "בתמרה", "זו", "התקדשי", "לי", "בזו", "ואמרינן", "מאן", "תנא", "התקדשי", "התקדשי"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid (viaFather : Bool) := viaFather

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["בו", "ובשלוחו", "אין", "בה", "ובשלוחה", "לא"]) ∧
    (valid f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 6 = ["ומי", "מצית", "מוקמת", "לה", "כרבי", "יהודה"]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BetrothalThroughFather
