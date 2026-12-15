import VerifiedTalmud.Catalog
/-! 32a:5. The first flag says the view is Rabbi Meir’s, the second that the plot is a field. The first tanna excludes fields; Rabbi Meir includes them. View 2 is Rabbi Yehuda, view 3 Rabbi Shimon. Rabbi Yehuda says it is not; Rabbi Shimon says its outer wall is its city wall, so it is. ר״ש in the Mishnah is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.FieldsAndHousesInTheWall
open Catalog

def words : List String := ["מתני׳", "כל", "שהוא", "לפנים", "מן", "החומה", "הרי", "הוא", "כבתי", "ערי", "חומה", "חוץ", "מן", "השדות", "ר'", "מאיר", "אומר", "אף", "השדות", "בית", "הבנוי", "בחומה", "ר'", "יהודה", "אומר", "אינו", "כבתי", "ערי", "חומה", "ר\"ש", "אומר", "כותל", "החיצון", "היא", "חומתו:"]

abbrev counts (meir isField : Bool) : Bool := !isField || meir
abbrev wallHouse (view : Nat) : Bool := view != 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["מאיר", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["ר'", "מאיר", "אומר", "אף", "השדות"]) ∧
    (counts true f = true ∧ counts false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 3 = ["כותל", "החיצון", "היא"]) ∧
    (wallHouse 2 = false ∧ wallHouse 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldsAndHousesInTheWall
