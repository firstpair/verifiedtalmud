import VerifiedTalmud.Catalog
/-! 17a:21–22. Camp anywhere. Where killed. -/
namespace Talmud.BuriedWhereKilled
open Catalog

def paragraph21 : List String := ["ר'", "יהודה", "בן", "תימא", "אומר", "אף", "חונין", "בכל", "מקום", "ובמקום", "שנהרגים", "שם", "נקברים:", "פשיטא", "מת", "מצוה", "הוא", "ומת", "מצוה", "קונה", "מקומו"]
def paragraph22 : List String := ["לא", "צריכא", "אף", "על", "גב"]

def words : List String := paragraph21 ++ paragraph22
abbrev buried4108 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tema» then decide ((words.drop 0).take 4 = ["ר'", "יהודה", "בן", "תימא"]) else
  false

theorem textualCase  :
    (inPassage «yehudah-b-tema» = true ∧
     (words.drop 0).take 9 = ["ר'", "יהודה", "בן", "תימא", "אומר", "אף", "חונין", "בכל", "מקום"]) ∧
    (buried4108 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yehudah-b-tema» = true ∧
     (words.drop 9).take 4 = ["ובמקום", "שנהרגים", "שם", "נקברים:"]) ∧
    (buried4108 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuriedWhereKilled
