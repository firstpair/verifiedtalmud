import VerifiedTalmud.Catalog
/-! 12b:3–4. The Temple stood 420 years. Eight jubilees of fifty leave twenty years: two cycles of seven and six more, so the sixth year, not the year after a Sabbatical Year. He counts the fiftieth year in both cycles, so a jubilee is forty-nine years. Then the remainder is a whole number of seven-year cycles and the destruction falls after a Sabbatical Year. -/
namespace Talmud.YearOfTheSecondDestruction
open Catalog

def paragraph3 : List String := ["ושניה", "במוצאי", "שביעית", "מי", "משכחת", "לה", "מכדי", "בית", "שני", "כמה", "קם", "ארבע", "מאה", "ועשרים", "ארבע", "מאה", "תמניא", "יובלי", "ארבסרי", "תרי", "שבוע", "פשו", "להו", "שית", "הוה", "ליה", "בשיתא", "בשבוע"]
def paragraph4 : List String := ["הא", "מני", "רבי", "יהודה", "היא", "דאמר", "שנת", "חמשים", "עולה", "לכאן", "ולכאן", "אייתי", "תמניא", "מתמניא", "יובלי", "והני", "שית", "הוי", "ארביסר", "אישתכח", "דבמוצאי", "שביעית", "חרוב"]

def words : List String := paragraph3 ++ paragraph4
abbrev yearInSeven (years cycle : Nat) : Nat := (years % cycle) % 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["ארבסרי", "תרי", "שבוע", "פשו", "להו", "שית"]) ∧
    (y = 420 → yearInSeven y 50 = 6) := by
  refine ⟨by decide, ?_⟩
  intro h; subst h; decide

theorem consequence (y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 8 = ["אייתי", "תמניא", "מתמניא", "יובלי", "והני", "שית", "הוי", "ארביסר"]) ∧
    (y = 420 → yearInSeven y 49 = 0) := by
  refine ⟨by decide, ?_⟩
  intro h; subst h; decide

end Talmud.YearOfTheSecondDestruction
