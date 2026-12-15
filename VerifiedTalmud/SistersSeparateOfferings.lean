import VerifiedTalmud.Catalog
/-! 3a:4–5. The number counts forbidden relationships transgressed in one lapse; the flag says the prohibitions are divided. Divided prohibitions bring one sin offering each, undivided ones only one in all. The flags say that the woman is his sister, his father’s sister and his mother’s sister. Rabbi Yitzḥak derives separate liability for each relationship; he is a tanna here and is left unnamed, since the catalog’s rabbi-yitzhak is the Amora. -/
namespace Talmud.SistersSeparateOfferings
open Catalog

def paragraph4 : List String := ["וכי", "מאחר", "דלאוין", "מוחלקים", "כרת", "דאחותו", "דכתב", "רחמנא", "ל\"ל"]
def paragraph5 : List String := ["לר\"י", "כדאית", "ליה", "לרבנן", "מיבעיא", "להו", "לומר", "שאין", "עונשין", "מן", "הדין", "לר'", "יצחק", "מפיק", "ליה", "לחייב", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]

def words : List String := paragraph4 ++ paragraph5
abbrev sinOfferingsFor (acts : Nat) (divided : Bool) : Nat := if divided then acts else min acts 1
abbrev offerings (sister fathersSister mothersSister : Bool) : Nat := (if sister then 1 else 0) + (if fathersSister then 1 else 0) + (if mothersSister then 1 else 0)

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכי", "מאחר", "דלאוין", "מוחלקים"]) ∧
    (sinOfferingsFor 3 true = 3 ∧ sinOfferingsFor 3 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 9 = ["לחייב", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]) ∧
    (offerings true true true = 3 ∧ offerings true false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SistersSeparateOfferings
