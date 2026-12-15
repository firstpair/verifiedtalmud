import VerifiedTalmud.Catalog
/-! 101a:12–13. The first flag marks the dye remaining a substance on the wool, the second that the Torah forbade visible benefit. The first proposal takes the burning as proof of the first flag. The flags are as before. The visible benefit alone requires burning, whatever is true of the dye. -/
namespace Talmud.OrlaDyeIsVisibleBenefit
open Catalog

def paragraph12 : List String := ["תא", "שמע", "בגד", "שצבעו", "בקליפי", "ערלה", "ידלק", "אלמא", "חזותא", "מילתא", "היא"]
def paragraph13 : List String := ["אמר", "רבא", "הנאה", "הנראה", "לעינים", "אסרה", "תורה", "דתניא", "(ויקרא", "יט,", "כג)", "ערלים", "לא", "יאכל", "אין", "לי", "אלא", "איסור", "אכילה", "מנין", "שלא", "יהנה", "ממנו", "ולא", "יצבע", "[בו]", "ולא", "ידליק", "בו", "את", "הנר"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustBurn (dyeSubstance visibleBenefit : Bool) : Bool := dyeSubstance || visibleBenefit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["בגד", "שצבעו", "בקליפי", "ערלה", "ידלק"]) ∧
    (mustBurn true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["הנאה", "הנראה", "לעינים", "אסרה", "תורה"]) ∧
    (mustBurn d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OrlaDyeIsVisibleBenefit
