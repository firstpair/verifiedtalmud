import VerifiedTalmud.Catalog
/-! 21a:12. Shimon the Timnite missed the previous evening in the study hall. Rabbi Yehuda ben Bava asks him why. The townspeople fed the unit and sent it away peacefully. The narrative alone does not establish permission. -/
namespace Talmud.AbsenceOfTheTimnite
open Catalog

def words : List String := ["והתניא", "מעשה", "בשמעון", "התימני", "שלא", "בא", "אמש", "לבית", "המדרש", "בשחרית", "מצאו", "[ר']", "יהודה", "בן", "בבא", "אמר", "לו", "מפני", "מה", "לא", "באת", "אמש", "לבית", "המדרש", "אמר", "לו", "בלשת", "באה", "לעירנו", "ובקשה", "לחטוף", "את", "כל", "העיר", "ושחטנו", "להם", "עגל", "והאכלנום", "ופטרנום", "לשלום"]

abbrev absence526 := (words.drop 4).take 5
abbrev outcome526 := words.reverse.take 3

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 2).take 2 = ["בשמעון", "התימני"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 11).take 4 = ["[ר']", "יהודה", "בן", "בבא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 2).take 7 = ["בשמעון", "התימני", "שלא", "בא", "אמש", "לבית", "המדרש"]) ∧
    (absence526 = ["שלא", "בא", "אמש", "לבית", "המדרש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 34).take 6 = ["ושחטנו", "להם", "עגל", "והאכלנום", "ופטרנום", "לשלום"]) ∧
    (outcome526.reverse = ["והאכלנום", "ופטרנום", "לשלום"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbsenceOfTheTimnite
