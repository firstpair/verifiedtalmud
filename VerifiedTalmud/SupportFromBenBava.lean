import VerifiedTalmud.Catalog
/-! 8a:4–5. The flag marks a minor. Rabbi Elazar, who states the rule, is not identified among his namesakes. The second flag marks the agreement of Rabbi Yehuda ben Bava. -/
namespace Talmud.SupportFromBenBava
open Catalog

def paragraph4 : List String := ["דתנן", "רבי", "אלעזר", "אומר", "מלמדין", "את", "הקטנה", "שתמאן", "בו"]
def paragraph5 : List String := ["ומי", "קאי", "והא", "אצרכו", "מצרכינן", "להו", "ולא", "דמיין", "להדדי", "אלא", "משום", "דקאי", "רבי", "יהודה", "בן", "בבא", "כותיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev instructed (minor : Bool) := minor
abbrev decisive (casesAlike bavaAgrees : Bool) := casesAlike || bavaAgrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 21).take 4 = ["רבי", "יהודה", "בן", "בבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 4).take 5 = ["מלמדין", "את", "הקטנה", "שתמאן", "בו"]) ∧
    (instructed m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 15).take 11 = ["ולא", "דמיין", "להדדי", "אלא", "משום", "דקאי", "רבי", "יהודה", "בן", "בבא", "כותיה"]) ∧
    (decisive false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SupportFromBenBava
