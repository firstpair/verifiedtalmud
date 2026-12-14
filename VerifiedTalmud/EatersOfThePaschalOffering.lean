import VerifiedTalmud.Catalog
/-! 78b:7–9. The flags mark Rabbi Natan’s view, slaughter for those registered and slaughter for those able to eat it. The verse repeats the rule, so slaughter not for the registered invalidates it. He followed Rabbi Natan, for whom failure to eat does not invalidate the offering. -/
namespace Talmud.EatersOfThePaschalOffering
open Catalog

def paragraph7 : List String := ["ולעכב", "לא", "והתניא", "(שמות", "יב,", "ד)", "במכסת", "מלמד", "שאין", "הפסח", "נשחט", "אלא", "למנויו", "יכול", "שחטו", "שלא", "למנויו", "יהא", "כעובר", "על", "המצוה", "וכשר", "ת\"ל", "איש", "לפי", "אכלו", "תכוסו", "הכתוב", "שנה", "עליו", "לעכב"]
def paragraph8 : List String := ["ואיתקש", "אוכלין", "למנויין"]
def paragraph9 : List String := ["אלא", "רב", "דאמר", "כרבי", "נתן", "דאמר", "אכילת", "פסחים", "לא", "מעכבא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev validPaschal (natanView forRegistered forEaters : Bool) := forRegistered && (natanView || forEaters)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 35).take 2 = ["רב", "דאמר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 37).take 2 = ["כרבי", "נתן"]) else
  false

theorem textualCase (n e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 27).take 4 = ["הכתוב", "שנה", "עליו", "לעכב"]) ∧
    (validPaschal n false e = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 40).take 4 = ["אכילת", "פסחים", "לא", "מעכבא"]) ∧
    (validPaschal true true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EatersOfThePaschalOffering
