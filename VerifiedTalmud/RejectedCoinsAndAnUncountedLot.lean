import VerifiedTalmud.Catalog
/-! 46b:11–13. Record use elsewhere and private use as different hypothetical grounds for retaining currency status. Use the edition’s uncounted hand of coins. For any list, the total is defined and appending a coin adds its value. The acquisition rule itself is reported by Huna. -/
namespace Talmud.RejectedCoinsAndAnUncountedLot
open Catalog

def paragraph11 : List String := ["וצריכא", "דאי", "אשמועינן", "פסלתו", "מלכות", "משום", "דלא", "סגי", "כלל", "אבל", "פסלתו", "מדינה", "דסגי", "ליה", "במדינה", "אחריתי", "אימא", "אכתי", "מטבע", "הוא", "ואין", "מטבע", "נקנה", "בחליפין"]
def paragraph12 : List String := ["ואי", "אשמועינן", "פסלתו", "מדינה", "משום", "דלא", "סגי", "ליה", "לא", "בצנעא", "ולא", "בפרהסיא", "אבל", "פסלתו", "מלכות", "דסגי", "ליה", "בצנעא", "אימא", "אכתי", "מטבע", "הוא", "ואין", "מטבע", "נקנה", "בחליפין", "צריכא"]
def paragraph13 : List String := ["אמר", "רבה", "אמר", "רב", "הונא", "מכור", "לי", "באלו", "קנה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev residualUse (elsewhere privateUse : Bool) := elsewhere || privateUse
abbrev lotPrice (coins : List Nat) := coins.sum

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 52).take 1 = ["רבה"]) else
  if p = «rav-huna» then decide ((words.drop 54).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 10).take 6 = ["פסלתו", "מדינה", "דסגי", "ליה", "במדינה", "אחריתי"] ∧
     (words.drop 37).take 5 = ["פסלתו", "מלכות", "דסגי", "ליה", "בצנעא"]) ∧
    (residualUse true false ∧ residualUse false true ∧ (true,false) ≠ (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (xs : List Nat) (v : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 51).take 9 = ["אמר", "רבה", "אמר", "רב", "הונא", "מכור", "לי", "באלו", "קנה"]) ∧
    (lotPrice (xs ++ [v]) = lotPrice xs + v) := by
  refine ⟨by decide, ?_⟩
  simp [lotPrice]

end Talmud.RejectedCoinsAndAnUncountedLot
