import VerifiedTalmud.Catalog
/-! 112b:17–18. The flag marks a deaf brother. He marries her and may never divorce her; the competent brother may divorce if he wishes. The first flag marks a deaf person, the second an imbecile. The Sages enacted marriage for the deaf but not for the imbecile, whose wives are exempt from ḥalitza and levirate marriage. -/
namespace Talmud.DeafAndImbecileMarriages
open Catalog

def paragraph17 : List String := ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואים", "לב'", "נכריות", "אחת", "חרשת", "ואחת", "פקחת", "מת", "חרש", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "כונס", "ואם", "רצה", "להוציא", "יוציא", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "חרש", "בעל", "חרשת", "כונס", "ואינו", "מוציא", "לעולם:"]
def paragraph18 : List String := ["גמ׳", "אמר", "רמי", "בר", "חמא", "מאי", "שנא", "חרש", "וחרשת", "דתקינו", "להו", "רבנן", "נשואין", "ומ\"ש", "דשוטה", "ושוטה", "דלא", "תקינו", "להו", "רבנן", "נשואין", "דתניא", "שוטה", "וקטן", "שנשאו", "נשים", "ומתו", "נשותיהן", "פטורות", "מן", "החליצה", "ומן", "היבום"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayDivorce (deaf : Bool) : Bool := !deaf
abbrev marriageEnacted (deaf imbecile : Bool) : Bool := deaf && !imbecile

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 41).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 36).take 4 = ["כונס", "ואינו", "מוציא", "לעולם:"]) ∧
    (mayDivorce d = !d ∧ marriageEnacted d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 45).take 8 = ["מאי", "שנא", "חרש", "וחרשת", "דתקינו", "להו", "רבנן", "נשואין"]) ∧
    (marriageEnacted true false = true ∧ marriageEnacted d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafAndImbecileMarriages
