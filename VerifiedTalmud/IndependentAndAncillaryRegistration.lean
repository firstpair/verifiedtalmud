import VerifiedTalmud.Catalog
/-! 91b:4. For the second Passover compare complete exclusion with the ability to join another group while lacking independent registration. The two rules differ exactly if a group is available. Compare the three readings for the second Passover. With a group Rabbi Yehuda’s result agrees with Rabbi Yosei’s independent permission. Without one it agrees with Rabbi Shimon’s exclusion. -/
namespace Talmud.IndependentAndAncillaryRegistration
open Catalog

def words : List String := ["וכי", "תימא", "אי", "הכי", "אפילו", "טפילה", "נמי", "בשני", "לא", "אהני", "ככל", "חקת", "הפסח", "לטפילה", "בעלמא"]
def context91bp3 : List String := ["במאי", "קמיפלגי", "רבי", "יהודה", "סבר", "(שמות", "יב,", "ד)", "במכסת", "נפשות", "ואפילו", "נשים", "וכי", "תימא", "א\"ה", "אפילו", "בשני", "נמי", "כתיב", "(במדבר", "ט,", "יג)", "חטאו", "ישא", "האיש", "ההוא", "איש", "אין", "אשה", "לא"]
def context91bp2 : List String := ["גופא", "אשה", "בראשון", "שוחטין", "עליה", "בפני", "עצמה", "ובשני", "עושין", "אותה", "טפילה", "לאחרים", "דברי", "ר'", "יהודה", "ר'", "יוסי", "אומר", "אשה", "בשני", "שוחטין", "עליה", "בפני", "עצמה", "ואין", "צ\"ל", "בראשון", "ר\"ש", "אומר", "אשה", "בראשון", "עושין", "אותה", "טפילה", "לאחרים", "בשני", "אין", "שוחטין", "עליה", "כל", "עיקר"]


def arrangement (others own attached : Bool) := own || (others && attached)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context91bp3.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context91bp2.drop 16).take 2 = ["יוסי", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((context91bp2.drop 27).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem effectOfComparison (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context91bp2.drop 7).take 5 = ["ובשני", "עושין", "אותה", "טפילה", "לאחרים"] ∧
     (context91bp3.drop 26).take 4 = ["איש", "אין", "אשה", "לא"] ∧
     (words.drop 4).take 5 = ["אפילו", "טפילה", "נמי", "בשני", "לא"] ∧
     (words.drop 9).take 6 = ["אהני", "ככל", "חקת", "הפסח", "לטפילה", "בעלמא"]) ∧
    (arrangement g false true ≠ arrangement g false false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem middlePosition (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 2 = ["לטפילה", "בעלמא"]) ∧
    ((arrangement g false true = arrangement g true false ↔ g = true) ∧ (arrangement g false true = arrangement g false false ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.IndependentAndAncillaryRegistration
