import VerifiedTalmud.Catalog
/-! 71a:13–14. The flags mark that the act is reaping and that it is stacking. Reaping before the omer had approval; stacking did not. The Gemara identifies the mishna as Rabbi Yehuda (bar Ilai). Three done with the Sages’ approval and three without: six. -/
namespace Talmud.SixPracticesOfTheMenOfJericho
open Catalog

def paragraph13 : List String := ["אנשי", "יריחו", "קוצרין", "ברצון", "חכמים", "וגודשין", "שלא", "ברצון", "חכמים", "[וכו']:", "מאן", "שמעת", "ליה", "דאמר", "מיחו", "ולא", "מיחו", "רבי", "יהודה"]
def paragraph14 : List String := ["וסבר", "ר'", "יהודה", "קצירה", "דאנשי", "יריחו", "ברצון", "חכמים", "הואי", "והא", "תניא", "ששה", "דברים", "עשו", "אנשי", "יריחו", "שלשה", "ברצון", "חכמים", "ושלשה", "שלא", "ברצון", "חכמים"]

def words : List String := paragraph13 ++ paragraph14
abbrev sagesApproved (isReaping isStacking : Bool) : Bool := isReaping && !isStacking
abbrev jerichoPractices (approved disapproved : Nat) : Nat := approved + disapproved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["אנשי", "יריחו", "קוצרין", "ברצון", "חכמים", "וגודשין", "שלא", "ברצון", "חכמים"]) ∧
    (sagesApproved r s = true ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (a d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 5 = ["ששה", "דברים", "עשו", "אנשי", "יריחו"]) ∧
    (a = 3 → d = 3 → jerichoPractices a d = 6) := by
  refine ⟨by decide, ?_⟩
  unfold jerichoPractices
  omega

end Talmud.SixPracticesOfTheMenOfJericho
