import VerifiedTalmud.Catalog
/-! 12b:14–15. The two expressions share the predicate of riding while naming the realm differently. The answer begins here and continues on 13a. It assigns light to the inner chambers and darkness to the outer ones. -/
namespace Talmud.RidingAndTheTwoDescriptionsOfLight
open Catalog

def paragraph14 : List String := ["שם", "אופנים", "ושרפים", "וחיות", "הקדש", "ומלאכי", "השרת", "וכסא", "הכבוד", "מלך", "אל", "חי", "רם", "ונשא", "שוכן", "עליהם", "בערבות", "שנאמר", "(תהלים", "סח,", "ה)", "סולו", "לרוכב", "בערבות", "ביה", "שמו", "ומנלן", "דאיקרי", "שמים", "אתיא", "רכיבה", "רכיבה", "כתיב", "הכא", "סולו", "לרוכב", "בערבות", "וכתיב", "התם", "(דברים", "לג,", "כו)", "רוכב", "שמים", "בעזרך"]
def paragraph15 : List String := ["וחשך", "וענן", "וערפל", "מקיפין", "אותו", "שנאמר", "(תהלים", "יח,", "יב)", "ישת", "חשך", "סתרו", "סביבותיו", "סוכתו", "חשכת", "מים", "עבי", "שחקים", "ומי", "איכא", "חשוכא", "קמי", "שמיא", "והכתיב", "[דניאל", "ב,", "כב]", "הוא", "(גלי)", "עמיקתא", "ומסתרתא", "ידע", "מה", "בחשוכא", "ונהורא", "עמיה", "שרי", "לא", "קשיא", "הא"]

def words : List String := paragraph14 ++ paragraph15
abbrev rider399 := [("Aravot","riding"),("heavens","riding")]
abbrev light399 (inner : Bool) := if inner then "light" else "darkness"

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 69).take 1 = ["[דניאל"]) else
  false

theorem textualCase  :
    (inPassage «daniel» = true ∧
     (words.drop 26).take 6 = ["ומנלן", "דאיקרי", "שמים", "אתיא", "רכיבה", "רכיבה"] ∧
     (words.drop 32).take 5 = ["כתיב", "הכא", "סולו", "לרוכב", "בערבות"] ∧
     (words.drop 37).take 8 = ["וכתיב", "התם", "(דברים", "לג,", "כו)", "רוכב", "שמים", "בעזרך"]) ∧
    ((rider399.map Prod.snd) = ["riding","riding"] ∧ (rider399.map Prod.fst) = ["Aravot","heavens"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «daniel» = true ∧
     (words.drop 45).take 5 = ["וחשך", "וענן", "וערפל", "מקיפין", "אותו"] ∧
     (words.drop 76).take 6 = ["ידע", "מה", "בחשוכא", "ונהורא", "עמיה", "שרי"]) ∧
    (light399 true = "light" ∧ light399 false = "darkness") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RidingAndTheTwoDescriptionsOfLight
