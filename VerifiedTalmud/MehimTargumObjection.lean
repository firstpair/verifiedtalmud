import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 68a:10–11. The flags mark an heir who is righteous and an estate that belonged to the wicked. The rendering is cited to explain Ḥiyya bar Rav’s reading. A true flag marks the conjunction at the head of the second clause. Rava takes the conjunction as opening a separate matter. -/
namespace Talmud.MehimTargumObjection
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "(אליעזר)", "מאי", "טעמא", "דחייא", "בר", "רב", "דכתיב", "(ישעיהו", "ה,", "יז)", "וחרבות", "מחים", "גרים", "יאכלו", "מאי", "משמע", "כדמתרגם", "רב", "יוסף", "ונכסיהן", "דרשיעיא", "צדיקיא", "יחסנון"]
def paragraph11 : List String := ["(ישעיהו", "ה,", "יז)", "ורעו", "כבשים", "כדברם", "אמר", "מנשיא", "בר", "ירמיה", "אמר", "רב", "כמדובר", "בם", "מאי", "כמדובר", "בם", "אמר", "אביי", "וחרבות", "מחים", "גרים", "יאכלו", "אמר", "ליה", "רבא", "בשלמא", "אי", "כתיב", "חרבות", "כדקאמרת", "השתא", "דכתיב", "וחרבות", "מילתא", "אחריתי", "קאמר"]

def words : List String := paragraph10 ++ paragraph11
abbrev inherits (righteous fromWicked : Bool) := righteous && fromWicked
abbrev sameTopic (conjunction : Bool) := !conjunction

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 5).take 3 = ["דחייא", "בר", "רב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 1 = ["יוסף"]) else
  if p = «rav» then decide ((words.drop 35).take 3 = ["אמר", "רב", "כמדובר"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 50).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph10.drop 9).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["ונכסיהן", "דרשיעיא", "צדיקיא", "יחסנון"]) ∧
    (inherits a b = true ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 5 = ["בשלמא", "אי", "כתיב", "חרבות", "כדקאמרת"] ∧
     (words.drop 56).take 6 = ["השתא", "דכתיב", "וחרבות", "מילתא", "אחריתי", "קאמר"]) ∧
    (sameTopic c = false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MehimTargumObjection
