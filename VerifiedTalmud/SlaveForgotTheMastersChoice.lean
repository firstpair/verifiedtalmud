import VerifiedTalmud.Catalog
/-! 88b:14–16. What a slave acquires belongs to his master. The first flag records that the shepherd gives the animal on condition that the master has no right in it, the second that it is given to the slave. The first flag records that the master forgot only after the blood was sprinkled, when the offering was still fit to be eaten. -/
namespace Talmud.SlaveForgotTheMastersChoice
open Catalog

def paragraph14 : List String := ["שכח", "מה", "שאמר", "לו", "רבו", "וכו':", "שלי", "מה", "שקנה", "עבד", "קנה", "רבו"]
def paragraph15 : List String := ["אמר", "אביי", "הולך", "אצל", "רועה", "הרגיל", "רבו", "אצלו", "דניחא", "ליה", "בתקנתא", "דרביה", "ומקני", "ליה", "חד", "מינייהו", "על", "מנת", "שאין", "לרבו", "רשות", "בו:"]
def paragraph16 : List String := ["שכח", "רבו", "מה", "שאמר", "לו", "וכו':", "אמר", "אביי", "לא", "שנו", "אלא", "ששכח", "אחר", "זריקה", "דבעידנא", "דאיזריק", "דם", "הוה", "חזי", "לאכיל'", "אבל", "שכח", "לפני", "זריקה", "דכי", "איזריק", "דם", "לא", "הוה", "חזי", "לאכילה", "חייבין", "לעשות", "פסח", "שני"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev slaveKeeps (giftExcludesMaster giftToSlave : Bool) := giftToSlave && giftExcludesMaster
abbrev mustBringSecond (forgotAfterSprinkling bothForgot : Bool) := bothForgot && !forgotAfterSprinkling

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 9 = ["ומקני", "ליה", "חד", "מינייהו", "על", "מנת", "שאין", "לרבו", "רשות"]) ∧
    (slaveKeeps e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["לא", "שנו", "אלא", "ששכח", "אחר", "זריקה"]) ∧
    (mustBringSecond f true = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SlaveForgotTheMastersChoice
