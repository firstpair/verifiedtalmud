import VerifiedTalmud.Catalog
/-! 53b:20. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ModestyExchange
open Catalog

def words : List String := ["ת\"ר", "מעשה", "באדם", "אחד", "שנשא", "אשה", "גידמת", "ולא", "הכיר", "בה", "עד", "יום", "מותה", "אמר", "רב", "בא", "וראה", "כמה", "צנועה", "אשה", "זו", "שלא", "הכיר", "בה", "בעלה", "אמר", "לו", "רבי", "חייא", "זו", "דרכה", "בכך", "אלא", "כמה", "צנוע", "אדם", "זה", "שלא", "הכיר", "באשתו:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["אמר", "רב"] else
  if p = «rabbi-chiyya» then atWords ["רבי", "חייא"] else
  []

theorem premise :
    witness «rav» = [13] ∧
    witness «rabbi-chiyya» = [27] ∧
    atWords ["ולא", "הכיר", "בה", "עד", "יום", "מותה"] = [7] ∧
    atWords ["שלא", "הכיר", "בה", "בעלה"] = [21] := by decide

theorem analysis :
    witness «rav» = [13] ∧
    witness «rabbi-chiyya» = [27] ∧
    atWords ["כמה", "צנועה", "אשה", "זו"] = [17] ∧
    atWords ["כמה", "צנוע", "אדם", "זה"] = [33] := by decide

end Talmud.ModestyExchange
