import VerifiedTalmud.Catalog
/-! 3b:9–10. Three for Rabbi Shimon, five for Rabbi Yehuda. Rabbi Shimon of the mishna is taken as Rabbi Shimon bar Yoḥai. “Shall lay” is two, “Elders” is two, and one is added so the court is not even. -/
namespace Talmud.FiveJudgesForLayingHands
open Catalog

def paragraph9 : List String := ["וכי", "תימא", "לא", "שנא", "והתנן", "סמיכת", "זקנים", "ועריפת", "עגלה", "בשלשה", "דברי", "ר'", "שמעון", "ר'", "יהודה", "אומר", "בחמשה"]
def paragraph10 : List String := ["ואמרינן", "מאי", "טעמא", "דרבי", "יהודה", "(ויקרא", "ד,", "טו)", "וסמכו", "שנים", "זקני", "שנים", "ואין", "בית", "דין", "שקול", "מוסיפין", "עליהן", "עוד", "אחד", "הרי", "כאן", "ה'"]

def words : List String := paragraph9 ++ paragraph10
abbrev panel (yehudaView : Bool) : Nat := if yehudaView then 5 else 3

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["יהודה", "(ויקרא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["סמיכת", "זקנים", "ועריפת", "עגלה", "בשלשה"]) ∧
    (panel false = 3 ∧ panel true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (lay elders : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 4 = ["וסמכו", "שנים", "זקני", "שנים"]) ∧
    (lay = 2 → elders = 2 → lay + elders + 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveJudgesForLayingHands
