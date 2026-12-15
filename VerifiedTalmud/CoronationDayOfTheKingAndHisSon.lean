import VerifiedTalmud.Catalog
/-! 10a:9. Rav Yehuda: the day on which the gentiles install their king. The first flag marks the king’s own coronation day, the second his son’s; either is a festival on which trade is forbidden. The baraita’s two days are the king’s own coronation day and his son’s, so the second also counts; the explanation is Rav Yehuda’s. -/
namespace Talmud.CoronationDayOfTheKingAndHisSon
open Catalog

def words : List String := ["ויום", "גינוסיא", "של", "מלכיהם", "וכו':", "מאי", "ויום", "גינוסיא", "של", "מלכיהם", "אמר", "רב", "יהודה", "יום", "שמעמידין", "בו", "עובדי", "כוכבים", "את", "מלכם", "והתניא", "יום", "גינוסיא", "ויום", "שמעמידין", "בו", "את", "מלכם", "לא", "קשיא", "הא", "דידיה", "הא", "דבריה"]

abbrev holiday (kingsOwn sonsCoronation : Bool) : Bool := kingsOwn || sonsCoronation
abbrev explainedBy (p : Person) : Bool := decide (p = «rav-yehudah-b-yechezkel»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 7 = ["יום", "שמעמידין", "בו", "עובדי", "כוכבים", "את", "מלכם"]) ∧
    (holiday true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 4 = ["הא", "דידיה", "הא", "דבריה"]) ∧
    (explainedBy «rav-yehudah-b-yechezkel» = true ∧ holiday false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CoronationDayOfTheKingAndHisSon
