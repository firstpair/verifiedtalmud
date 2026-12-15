import VerifiedTalmud.Catalog
/-! 30a:17–19. The base is the lesser of the sale price and his present worth. Sold for one hundred dinars and grown to two hundred, he reckons from one hundred. Again the lesser value: he reckons from his present one hundred, by “according to his years”. -/
namespace Talmud.SlaveRedeemedAtTheLowerPrice
open Catalog

def paragraph17 : List String := ["והתם", "מנלן", "דתניא", "נמכר", "במנה", "והשביח", "ועמד", "על", "מאתים", "מנין", "שאין", "מחשבין", "אלא", "ממנה", "שנאמר", "(ויקרא", "כה,", "נא)", "מכסף", "מקנתו"]
def paragraph18 : List String := ["נמכר", "במאתים", "והכסיף", "ועמד", "על", "מנה", "מנין", "שאין", "מחשבין", "אלא", "ממנה", "שנאמר", "(ויקרא", "כה,", "נב)", "כפי", "שניו"]
def paragraph19 : List String := ["ואין", "לי", "אלא", "עבד", "עברי", "הנמכר", "לעובד", "כוכבים", "שנגאל", "וידו", "על", "העליונה", "נמכר", "לישראל", "מנין", "ת\"ל", "{ויקרא", "כה", "}", "שכיר", "{דברים", "טו", "}", "שכיר", "לגזירה", "שוה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev redemptionBase (soldFor worth : Nat) : Nat := min soldFor worth

theorem textualCase (n : Nat) :
    ((words.drop 3).take 6 = ["נמכר", "במנה", "והשביח", "ועמד", "על", "מאתים"]) ∧
    (n = 200 → redemptionBase 100 n = 100) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (n : Nat) :
    ((words.drop 20).take 6 = ["נמכר", "במאתים", "והכסיף", "ועמד", "על", "מנה"]) ∧
    (n = 200 → redemptionBase n 100 = 100) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.SlaveRedeemedAtTheLowerPrice
