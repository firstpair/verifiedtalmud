import VerifiedTalmud.Catalog
/-! 11a:18–20. The first flag marks a sheaf behind the harvester, the second that taking it would mean going back. A sheaf before him is not forgotten; one behind him is, since it falls under “you shall not go back”. The first flag marks forgetting while the owner is in town, the second the derivation from “it shall be”. Rav Ashi derives it from “it shall be”, since “you shall not go back” is needed for the sheaf behind him. -/
namespace Talmud.BehindHimIsForgotten
open Catalog

def paragraph18 : List String := ["ואכתי", "מיבעי", "ליה", "לכדתנן", "שלפניו", "אין", "שכחה", "שלאחריו", "יש", "שכחה", "שהוא", "בבל", "תשוב"]
def paragraph19 : List String := ["זה", "הכלל", "כל", "שהוא", "בבל", "תשוב", "שכחה", "כל", "שאינו", "בבל", "תשוב", "אינו", "שכחה"]
def paragraph20 : List String := ["אמר", "רב", "אשי", "אמר", "קרא", "(דברים", "כד,", "יט)", "יהיה", "לרבות", "שכחת", "העיר"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev forgottenSheaf (behind wouldGoBack : Bool) : Bool := behind && wouldGoBack
abbrev townForgetting (inTown fromIhyeh : Bool) : Bool := !inTown || fromIhyeh

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 26).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 6 = ["שלפניו", "אין", "שכחה", "שלאחריו", "יש", "שכחה"]) ∧
    (forgottenSheaf false g = false ∧ forgottenSheaf true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 34).take 4 = ["יהיה", "לרבות", "שכחת", "העיר"]) ∧
    (townForgetting true true = true ∧ townForgetting false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BehindHimIsForgotten
