import VerifiedTalmud.Catalog
/-! 5a:15. Use Rav Mattana’s word יהיה, with ten for yod and five for he. Count all four letters and compare the result directly with the mishna. Use bar Padda’s explanation on 5b that shaving and offerings supply the thirtieth day. The calculation separates his underlying count from the number used in the mishna. -/
namespace Talmud.OrdinaryTermAndTwoReckonings
open Catalog

def words : List String := ["מתני'", "סתם", "נזירות", "ל'", "יום:"]
def context5ap16 : List String := ["גמ'", "מנהני", "מילי", "אמר", "רב", "מתנא", "אמר", "קרא", "(במדבר", "ו,", "ה)", "קדוש", "יהיה", "יהיה", "בגמטריא", "תלתין", "הוו"]
def context5ap17 : List String := ["בר", "פדא", "אמר", "כנגד", "נזיר", "נזרו", "האמורים", "בתורה", "ל'", "חסר", "אחת"]
def context5bp3 : List String := ["אמר", "לך", "בר", "פדא", "איידי", "דאיכא", "יום", "תלתין", "דמגלח", "ומביא", "קרבנותיו", "משום", "הכי", "תנא", "שלשים"]


def displayed (count : Nat) (includeService : Bool) :=
  count + if includeService then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((context5ap16.drop 3).take 3 = ["אמר", "רב", "מתנא"]) else
  if p = «bar-padda» then decide ((context5ap17.drop 0).take 3 = ["בר", "פדא", "אמר"]) else
  false

theorem letters :
    (inPassage «rav-matenah» = true ∧
     (context5ap16.drop 13).take 4 = ["יהיה", "בגמטריא", "תלתין", "הוו"] ∧
     (words.drop 1).take 4 = ["סתם", "נזירות", "ל'", "יום:"]) ∧
    (displayed (10+5+10+5) false = 30 ∧ 2 * (10+5) = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lastDay (n : Nat) :
    (inPassage «bar-padda» = true ∧
     (context5bp3.drop 4).take 7 = ["איידי", "דאיכא", "יום", "תלתין", "דמגלח", "ומביא", "קרבנותיו"] ∧
     (words.drop 0).take 5 = ["מתני'", "סתם", "נזירות", "ל'", "יום:"]) ∧
    ((displayed n true = 30 ↔ n = 29) ∧ (displayed n false = 30 ↔ n = 30)) := by
  refine ⟨by decide, ?_⟩
  unfold displayed
  simp <;> omega

end Talmud.OrdinaryTermAndTwoReckonings
