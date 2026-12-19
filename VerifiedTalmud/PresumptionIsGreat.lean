import VerifiedTalmud.Catalog
/-! 69b:8–9. Priests, Levites, Israelites. Presumption is great. -/
namespace Talmud.PresumptionIsGreat
open Catalog

def paragraph8 : List String := ["כהני", "לויי", "וישראלי", "מנלן", "דסליקו", "דכתיב", "(עזרא", "ב,", "ע)", "וישבו", "הכהנים", "והלוים", "ומן", "העם", "והמשוררים", "והשוערים", "והנתינים", "בעריהם", "וכל", "ישראל", "בעריהם"]
def paragraph9 : List String := ["חללי", "גירי", "וחרורי", "חללי", "מנלן", "דתניא", "ר'", "יוסי", "אומר", "גדולה", "חזקה", "שנא'", "(עזרא", "ב,", "סא)", "ומבני", "הכהנים", "בני", "חביה", "בני", "הקוץ", "בני", "ברזילי", "אשר", "לקח", "מבנות", "ברזילי", "הגלעדי", "אשה", "ויקרא", "על", "שמם", "אלה", "בקשו", "כתבם", "המתייחשים", "ולא", "נמצאו", "ויגואלו", "מן", "הכהונה", "ויאמר", "התרשתא", "להם", "אשר", "לא", "יאכלו", "מקדש", "הקדשים", "עד", "עמוד", "כהן", "לאורים", "ותומים"]

def words : List String := paragraph8 ++ paragraph9
abbrev returned4587 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 5 = ["וישבו", "הכהנים", "והלוים", "ומן", "העם"]) ∧
    (returned4587 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 5 = ["ר'", "יוסי", "אומר", "גדולה", "חזקה"]) ∧
    (returned4587 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionIsGreat
