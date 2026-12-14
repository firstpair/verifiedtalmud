import VerifiedTalmud.Catalog
/-! 74b:16–17. The first flag marks a reading about sacrificial food, the second that another verse already bars her from it. Since that verse already bars her, the reading is needless. The first flag marks a passage that includes converts and freed maidservants, the second that they eat teruma. They do not, so the passage cannot be about teruma. -/
namespace Talmud.BirthImpurityAndTeruma
open Catalog

def paragraph16 : List String := ["רבא", "אמר", "בלא", "הנך", "נפישן", "לא", "מצית", "אמרת", "אמר", "קרא", "וכפר", "עליה", "הכהן", "וטהרה", "מכלל", "שהיא", "טמאה", "ואי", "ס\"ד", "בקדשים", "איקרי", "כאן", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "אלא", "שמע", "מינה", "בתרומה"]
def paragraph17 : List String := ["מתקיף", "לה", "רב", "שישא", "בריה", "דרב", "אידי", "ומי", "מצית", "אמרת", "תרומה", "כתיבא", "הכא", "והתניא", "(ויקרא", "יב,", "ב)", "דבר", "אל", "בני", "ישראל", "אין", "לי", "אלא", "בני", "ישראל", "גיורת", "ושפחה", "משוחררת", "מנין", "תלמוד", "לומר", "אשה", "ואי", "סלקא", "דעתך", "בתרומה", "גיורת", "ושפחה", "בנות", "מיכל", "תרומה", "נינהו"]

def words : List String := paragraph16 ++ paragraph17
abbrev refersTo (sacrificial alreadyBarred : Bool) := !(sacrificial && alreadyBarred)
abbrev coveredByTeruma (includesConverts convertsEat : Bool) := !includesConverts || convertsEat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "בלא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 38).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 17).take 5 = ["ואי", "ס\"ד", "בקדשים", "איקרי", "כאן"]) ∧
    (refersTo true true = false ∧ refersTo false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 73).take 6 = ["גיורת", "ושפחה", "בנות", "מיכל", "תרומה", "נינהו"]) ∧
    (coveredByTeruma true false = false ∧ coveredByTeruma false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BirthImpurityAndTeruma
