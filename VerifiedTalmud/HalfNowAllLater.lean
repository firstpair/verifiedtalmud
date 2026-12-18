import VerifiedTalmud.Catalog
/-! 49b:3–7. Count halves. The first flag says whether the payment is for the increase in her value rather than for the offspring, the second whether her husband has died. Rabban Shimon ben Gamliel’s view. She had no share in it from the outset. -/
namespace Talmud.HalfNowAllLater
open Catalog

def paragraph3 : List String := ["ל\"ק", "הא", "רבנן", "הא", "רשב\"ג"]
def paragraph4 : List String := ["אי", "רשב\"ג", "מאי", "אריא", "לאחר", "מיתה", "אפי'", "מחיים", "נמי", "אית", "לה", "פלגא", "מחיים", "אית", "לה", "פלגא", "לאחר", "מיתה", "כוליה"]
def paragraph5 : List String := ["ואיבעית", "אימא", "הא", "והא", "רשב\"ג", "כאן", "בשבח", "ולדות", "כאן", "בדמי", "ולדות"]
def paragraph6 : List String := ["אמרי", "משבח", "ולדות", "לישמע", "דמי", "ולדות", "ומדרשב\"ג", "לישמע", "לרבנן"]
def paragraph7 : List String := ["אמרי", "לא", "שבח", "ולדות", "דשייכא", "ידה", "בגוייהו", "זכיא", "בהו", "בכולהו", "דמי", "ולדות", "דלא", "שייכא", "ידה", "בגוייהו", "לא", "זכיא", "בהו", "כלל:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev share2244 (improvement afterDeath : Bool) : Nat := if improvement then (if afterDeath then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 4).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 17).take 7 = ["מחיים", "אית", "לה", "פלגא", "לאחר", "מיתה", "כוליה"]) ∧
    (share2244 true false = 1 ∧ share2244 true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 54).take 10 = ["דמי", "ולדות", "דלא", "שייכא", "ידה", "בגוייהו", "לא", "זכיא", "בהו", "כלל:"]) ∧
    (share2244 false true = 0 ∧ share2244 false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfNowAllLater
