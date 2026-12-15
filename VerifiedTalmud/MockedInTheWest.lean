import VerifiedTalmud.Catalog
/-! 34b:7–9. The first flag marks a deposit, the second an intentional false oath. With a deposit, an intentional oath is not treated like an unwitting one. Rabbi Shimon in a baraita is Rabbi Shimon bar Yoḥai. They mocked it, since the comparison could be drawn from the oath of testimony instead; for an unwitting oath (second flag false) the deposit is treated alike either way. -/
namespace Talmud.MockedInTheWest
open Catalog

def paragraph7 : List String := ["ר\"ש", "אומר", "חייב", "כאן", "וחייב", "בפקדון", "כו':"]
def paragraph8 : List String := ["מחכו", "עלה", "במערבא", "מאי", "חוכא"]
def paragraph9 : List String := ["דקתני", "מה", "לפקדון", "שכן", "לא", "עשה", "בו", "מושבע", "כנשבע", "מזיד", "כשוגג"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev likeUnwitting (deposit intentional : Bool) : Bool := !(deposit && intentional)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["שכן", "לא", "עשה", "בו", "מושבע", "כנשבע", "מזיד", "כשוגג"]) ∧
    (likeUnwitting true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 3 = ["מחכו", "עלה", "במערבא"]) ∧
    (likeUnwitting d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MockedInTheWest
