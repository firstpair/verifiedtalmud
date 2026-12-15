import VerifiedTalmud.Catalog
/-! 119b:12. Rav Yehuda: he is called katzra and takes the short shreds; where black threads lie on a white garment he takes all of them, otherwise up to three (the mishna’s number). The flag marks black on white. Rav Yehuda counts all threads; his son Yitzḥak (rav-yitzhak-b-rav-yehudah, identified by “my son”) is strict about them. The first flag marks the strict practice, the second threads that would be removed. -/
namespace Talmud.LaundererShredsAndFringeMeasure
open Catalog

def words : List String := ["אם", "היה", "שחור", "[וכו']:", "א\"ר", "יהודה", "קצרא", "שמיה", "וקצרא", "שקיל", "ליה", "אמר", "רב", "יהודה", "הכל", "עולין", "למנין", "תכלת", "ויצחק", "ברי", "קפיד", "עלייהו:"]

abbrev launderTakes (blackOnWhite : Bool) (threads : Nat) : Nat := if blackOnWhite then threads else min threads 3
abbrev countsThreads (strict looseThreads : Bool) : Bool := !(strict && looseThreads)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 18).take 2 = ["ויצחק", "ברי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 6).take 5 = ["קצרא", "שמיה", "וקצרא", "שקיל", "ליה"]) ∧
    (launderTakes true 7 = 7 ∧ launderTakes false 7 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 14).take 7 = ["הכל", "עולין", "למנין", "תכלת", "ויצחק", "ברי", "קפיד"]) ∧
    (countsThreads false t = true ∧ countsThreads true true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LaundererShredsAndFringeMeasure
