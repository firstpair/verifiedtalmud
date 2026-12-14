import VerifiedTalmud.Catalog
/-! 24b:14. The first flag marks the merit of Rabbi Ḥanina ben Dosa, the second the world’s own merit. The voice says the world is fed for his sake. The Hebrew says “Ḥanina My son”; the context is the stories of Rabbi Ḥanina ben Dosa. A kav of carobs lasts him from one Shabbat eve to the next, so seven days use one kav. -/
namespace Talmud.KavOfCarobsForHanina
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "בכל", "יום", "ויום", "בת", "קול", "יוצאת", "ואומרת", "כל", "העולם", "כולו", "ניזון", "בשביל", "חנינא", "בני", "וחנינא", "בני", "דיו", "בקב", "חרובים", "מע\"ש", "לע\"ש", "הוה", "רגילא", "דביתהו", "למיחמא", "תנורא", "כל", "מעלי", "דשבתא", "ושדייא", "אקטרתא"]

abbrev worldFed (haninaMerit ownMerit : Bool) : Bool := haninaMerit || ownMerit
abbrev kavs (days : Nat) : Nat := days / 7

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "בכל"]) else
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 16).take 3 = ["בשביל", "חנינא", "בני"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 12).take 7 = ["כל", "העולם", "כולו", "ניזון", "בשביל", "חנינא", "בני"]) ∧
    (worldFed true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 21).take 3 = ["דיו", "בקב", "חרובים"]) ∧
    (kavs 7 = 1 ∧ kavs 14 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KavOfCarobsForHanina
