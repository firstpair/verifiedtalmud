import VerifiedTalmud.Catalog
/-! 14b:4. The first flag marks the evening prayer and the second Eretz Yisrael. They say the opening words and the closing words, joined to “True”; Rav Yosef praises the tradition. -/
namespace Talmud.ShortenedThirdPortionInTheWest
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "כמה", "מעליא", "הא", "שמעתתא", "דכי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר", "אמרי", "במערבא", "ערבית", "דבר", "אל", "בני", "ישראל", "ואמרת", "אליהם", "אני", "ה'", "אלהיכם", "אמת"]

abbrev fullThirdPortion (evening inWest : Bool) := !(evening && inWest)
abbrev partsSaid (opening closing : Nat) : Nat := opening + closing

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "כמה"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 9).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 14).take 3 = ["אמרי", "במערבא", "ערבית"]) ∧
    (fullThirdPortion true w = !w ∧ fullThirdPortion false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 17).take 10 = ["דבר", "אל", "בני", "ישראל", "ואמרת", "אליהם", "אני", "ה'", "אלהיכם", "אמת"]) ∧
    (o = 1 → c = 1 → partsSaid o c = 2) := by
  refine ⟨by decide, ?_⟩
  unfold partsSaid
  omega

end Talmud.ShortenedThirdPortionInTheWest
