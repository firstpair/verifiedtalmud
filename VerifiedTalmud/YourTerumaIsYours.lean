import VerifiedTalmud.Catalog
/-! 23a:3–4. The first flag marks food forbidden to him, the second food fit for others. One may make an eiruv for a nazirite with wine and for an Israelite with teruma, since it is fit for others. The first flag marks a ban on eating, the second a verse calling it yours. Rav Pappa reads “your teruma” as yours for benefit. -/
namespace Talmud.YourTerumaIsYours
open Catalog

def paragraph3 : List String := ["והרי", "תרומה", "דרחמנא", "אמר", "(ויקרא", "כב,", "י)", "וכל", "זר", "לא", "יאכל", "קדש", "ותנן", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"]
def paragraph4 : List String := ["אמר", "רב", "פפא", "שאני", "התם", "דאמר", "קרא", "(במדבר", "יח,", "כז)", "תרומתכם", "שלכם", "תהא", "ואידך", "תרומתכם", "דכל", "ישראל", "קאמר"]

def words : List String := paragraph3 ++ paragraph4
abbrev eruvValid (forbiddenToHim fitForOthers : Bool) := !forbiddenToHim || fitForOthers
abbrev mayBenefit (eatingBanned verseYours : Bool) := !eatingBanned || verseYours

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 18).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"]) ∧
    (eruvValid true true = true ∧ eruvValid true false = false ∧ eruvValid false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 28).take 3 = ["תרומתכם", "שלכם", "תהא"]) ∧
    (mayBenefit true true = true ∧ mayBenefit true false = false ∧ mayBenefit false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YourTerumaIsYours
