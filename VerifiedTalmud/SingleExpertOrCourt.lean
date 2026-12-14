import VerifiedTalmud.Catalog
/-! 25b:10–11. A single judge suffices when he is an expert; otherwise three are needed. Two are not a court, so the permission to marry her does not extend to one of two. -/
namespace Talmud.SingleExpertOrCourt
open Catalog

def paragraph10 : List String := ["לעולם", "בחד", "וכדאמר", "רב", "חסדא", "אמר", "ר'", "יוחנן", "ביחיד", "מומחה", "הכא", "נמי", "ביחיד", "מומחה:"]
def paragraph11 : List String := ["מיאנה", "או", "שחלצה", "וכו':", "טעמא", "דב\"ד", "הא", "בתרי", "לא"]

def words : List String := paragraph10 ++ paragraph11
abbrev dissolves (judges : Nat) (expert : Bool) := expert || decide (3 ≤ judges)
abbrev court (judges : Nat) := decide (3 ≤ judges)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["וכדאמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["יוחנן", "ביחיד", "מומחה"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["ביחיד", "מומחה", "הכא", "נמי", "ביחיד"]) ∧
    (dissolves 1 true = true ∧ dissolves 1 false = false ∧ dissolves 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 3 = ["הא", "בתרי", "לא"]) ∧
    (court 2 = false ∧ court 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SingleExpertOrCourt
