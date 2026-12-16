import VerifiedTalmud.Catalog
/-! 10a:2. Rav Yehuda reports Rav’s answer to the question about Samson in Judges 13. The two speech verbs mark the order. The report closes with an image of abundance, comparing seed to a rushing stream. -/
namespace Talmud.SamsonsBlessingInTheReportOfRav
open Catalog

def words : List String := ["(שופטים", "יג,", "כד)", "ויגדל", "הנער", "ויברכהו", "ה'", "במה", "ברכו", "אמר", "רב", "יהודה", "אמר", "רב", "שברכו", "באמתו", "אמתו", "כבני", "אדם", "וזרעו", "כנחל", "שוטף"]

abbrev chain120 := (words.drop 9).take 5
abbrev simile120 := words.reverse.take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    (chain120 = ["אמר","רב","יהודה","אמר","רב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 3 = ["וזרעו", "כנחל", "שוטף"]) ∧
    (simile120.reverse = ["וזרעו","כנחל","שוטף"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamsonsBlessingInTheReportOfRav
