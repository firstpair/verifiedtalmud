import VerifiedTalmud.Catalog
/-! 29a:17. In Rav Yehuda’s report from Rav the first objection concerns having personally been a primary source. The proposed alternative on the next side removes that feature while holding the kind fixed. Distinguish a person’s status in the given instance from what is possible for the kind. Under the former restriction, the two objection tests differ exactly when the latter possibility remains. -/
namespace Talmud.AWeakerCaseOfImmersion
open Catalog

def words : List String := ["תיתי"]
def context29ap15 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מן", "התורה", "אין", "לו", "מדין", "קל", "וחומר", "יש", "לו", "ומה", "טבול", "יום", "שמותר", "בחולין", "פוסל", "בתרומה", "ככר", "שני", "שפסול", "בחולין", "אינו", "דין", "שיעשה", "שלישי", "בתרומה"]
def context29ap16 : List String := ["איכא", "למיפרך", "מה", "לטבול", "יום", "שכן", "אב", "הטומאה"]
def context29bp1 : List String := ["מטבול", "יום", "דשרץ"]
def context29bp2 : List String := ["מה", "לטבול", "יום", "דשרץ", "שכן", "במינו", "אב", "הטומאה"]


def challenge (byKind personally kind : Bool) := if byKind then kind else personally

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context29ap15.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((context29ap15.drop 3).take 2 = ["אמר", "רב"]) else
  false

theorem newSource (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context29ap16.drop 5).take 3 = ["שכן", "אב", "הטומאה"] ∧
     (context29bp1.drop 0).take 3 = ["מטבול", "יום", "דשרץ"] ∧
     (words.drop 0).take 1 = ["תיתי"]) ∧
    (challenge k true true ≠ challenge k false true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem remainingObjection (k : Bool) :
    ((context29bp1.drop 0).take 3 = ["מטבול", "יום", "דשרץ"] ∧
     (context29bp2.drop 4).take 4 = ["שכן", "במינו", "אב", "הטומאה"] ∧
     (words.drop 0).take 1 = ["תיתי"]) ∧
    (challenge true false k ≠ challenge false false k ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.AWeakerCaseOfImmersion
