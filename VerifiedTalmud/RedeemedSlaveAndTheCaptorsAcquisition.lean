import VerifiedTalmud.Catalog
/-! 37b:18–19. The first flag says the redemption came after the owner despaired, the second that the gentile captor acquired the slave’s labor. On Rava’s reading the slave serves the second master only after despair; the question is from whom he acquired him. The captor acquired him for his labor, as Reish Lakish derives that a gentile acquires a gentile for his labor, and the redeemer acquires from him. -/
namespace Talmud.RedeemedSlaveAndTheCaptorsAcquisition
open Catalog

def paragraph18 : List String := ["ולרבא", "דאמר", "לאחר", "יאוש", "ולרבו", "שני", "רבו", "שני", "ממאן", "קני", "ליה", "משבאי", "שבאי", "גופיה", "מי", "קני", "ליה"]
def paragraph19 : List String := ["אין", "קני", "ליה", "למעשה", "ידיו", "דאמר", "ריש", "לקיש", "מנין", "לעובד", "כוכבים", "שקנה", "את", "העובד", "כוכבים", "למעשה", "ידיו", "שנאמר", "(ויקרא", "כה,", "מה)", "וגם", "מבני", "התושבים", "הגרים", "עמכם", "מהם", "תקנו", "אתם", "קונים", "מהם"]

def words : List String := paragraph18 ++ paragraph19
abbrev secondMasterOwns (afterDespair captorAcquiredLabor : Bool) : Bool := afterDespair && captorAcquiredLabor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["ולרבא", "דאמר", "לאחר", "יאוש", "ולרבו", "שני"]) ∧
    (secondMasterOwns false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 4 = ["קני", "ליה", "למעשה", "ידיו"]) ∧
    (secondMasterOwns true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RedeemedSlaveAndTheCaptorsAcquisition
