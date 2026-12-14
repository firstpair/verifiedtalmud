import VerifiedTalmud.Catalog
/-! 137a:3–5. The flags mark a sheep and an ox. By the analogy with Job’s “shearing of my sheep”, only sheep owe the first shearing. For the firstborn, the ban on shearing is applied to the ox as well as the flock, so an analogy from there would include oxen. -/
namespace Talmud.FirstShearingOnlyFromSheep
open Catalog

def paragraph3 : List String := ["ראשית", "הגז", "אינו", "נוהג", "אלא", "ברחלים:", "מנא", "הני", "מילי", "אמר", "רב", "חסדא", "אתיא", "גיזה", "גיזה", "כתיב", "הכא", "(דברים", "יח,", "ד)", "ראשית", "גז", "צאנך", "תתן", "לו", "וכתיב", "התם", "(איוב", "לא,", "כ)", "ומגז", "כבשי", "יתחמם", "מה", "להלן", "כבשים", "אף", "כאן", "כבשים"]
def paragraph4 : List String := ["ונילף", "גיזה", "גיזה", "מבכור", "דתניא", "(דברים", "טו,", "יט)", "לא", "תעבוד", "בבכור", "שורך", "ולא", "תגוז", "בכור", "צאנך", "אין", "לי", "אלא", "שור", "בעבודה", "וצאן", "בגיזה"]
def paragraph5 : List String := ["מנין", "ליתן", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "ת\"ל", "לא", "תעבוד", "ולא", "תגוז"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev firstFleeceDue (sheep ox : Bool) : Bool := sheep && !ox
abbrev firstbornShearBan (sheep ox : Bool) : Bool := sheep || ox

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 3 = ["אתיא", "גיזה", "גיזה"]) ∧
    (firstFleeceDue true false = true ∧ firstFleeceDue false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 62).take 6 = ["מנין", "ליתן", "האמור", "של", "זה", "בזה"]) ∧
    (firstbornShearBan false true = true ∧ firstFleeceDue false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstShearingOnlyFromSheep
