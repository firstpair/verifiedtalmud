import VerifiedTalmud.Catalog
/-! 104b:21. Use the five stated alternatives for an unspecified meal offering. The anonymous ruling allows choice. Rabbi Yehuda restricts it to fine flour. Accept the baraita’s premise that the fine-flour offering opens the biblical list. Two selections satisfying the priority rule must then agree. -/
namespace Talmud.FirstInTheTextAndFirstChoice
open Catalog

def words : List String := ["הרי", "עלי", "מנחה", "יביא", "איזהו", "שירצה", "[וכו']:", "תנא", "הואיל", "ופתח", "בו", "הכתוב", "תחלה"]

def context104bp14 : List String := ["הרי", "עלי", "מנחה", "יביא", "איזו", "שירצה", "רבי", "יהודה", "אומר", "יביא", "מנחת", "הסולת", "שהיא", "מיוחדת", "שבמנחות"]
inductive Offering where
  | flour | shallow | deep | loaf | wafer
  deriving DecidableEq
def eligible (requireFirst : Bool) (m : Offering) := !requireFirst || m == .flour
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context104bp14.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Offering) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["הרי", "עלי", "מנחה", "יביא", "איזהו", "שירצה", "[וכו']:"]) ∧
    (((context104bp14.drop 9).take 6 = ["יביא", "מנחת", "הסולת", "שהיא", "מיוחדת", "שבמנחות"]) ∧ (eligible false m ≠ eligible true m ↔ m ≠ .flour)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Offering) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["הואיל", "ופתח", "בו", "הכתוב", "תחלה"]) ∧
    (((context104bp14.drop 9).take 6 = ["יביא", "מנחת", "הסולת", "שהיא", "מיוחדת", "שבמנחות"]) ∧ (eligible true a = true → eligible true b = true → a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstInTheTextAndFirstChoice
