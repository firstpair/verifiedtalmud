import VerifiedTalmud.Catalog
/-! 11a:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MajorityPaschalArgument
open Catalog

def words : List String := ["מר", "בריה", "דרבינא", "אמר", "אתיא", "משבירת", "עצם", "בפסח", "דאמר", "רחמנא", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "וניחוש", "שמא", "ניקב", "קרום", "של", "מוח", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «mar-b-ravina» then atWords ["מר", "בריה", "דרבינא"] else
  []

theorem premise :
    witness «mar-b-ravina» = [0] ∧
    atWords ["אתיא", "משבירת", "עצם", "בפסח"] = [4] ∧
    atWords ["ועצם", "לא", "תשברו", "בו"] = [13] := by decide

theorem analysis :
    witness «mar-b-ravina» = [0] ∧
    atWords ["וניחוש", "שמא", "ניקב", "קרום", "של", "מוח"] = [17] ∧
    atWords ["משום", "דאמרינן", "זיל", "בתר", "רובא"] = [25] := by decide

end Talmud.MajorityPaschalArgument
