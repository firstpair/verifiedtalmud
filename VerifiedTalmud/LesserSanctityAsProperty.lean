import VerifiedTalmud.Catalog
/-! 12b:12–13. Offerings of lesser sanctity are their owner’s property (first flag), so denying them (second flag) is a trespass against the Lord. Rava raises this against Rav Naḥman (ר"נ). He speaks of a firstborn from outside the Land, following Rabbi Shimon: if it came unblemished (first flag) and was already brought (second flag) it is offered, but it is not brought ab initio, so it counts as the priest’s property. ר"ש here is the Tanna Rabbi Shimon bar Yoḥai, and Ravina is taken as Ravina I. -/
namespace Talmud.LesserSanctityAsProperty
open Catalog

def paragraph12 : List String := ["ואיתיביה", "רבא", "לר\"נ", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים.", "שהן", "ממונו", "דברי", "ר'", "יוסי", "הגלילי"]
def paragraph13 : List String := ["ומשני", "רבינא", "בבכור", "בחו\"ל", "ואליבא", "דר\"ש", "דאמר", "אם", "באו", "תמימים", "יקרבו", "אם", "באו", "אין", "לכתחלה", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev trespassByDenial (ownersProperty denied : Bool) := ownersProperty && denied
abbrev offeredFromAbroad (unblemished cameAlready : Bool) := unblemished && cameAlready

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואיתיביה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["לר\"נ"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 12).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  if p = «ravina-(i)» then decide ((words.drop 15).take 2 = ["ומשני", "רבינא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 1 = ["דר\"ש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["לרבות", "קדשים", "קלים.", "שהן", "ממונו"]) ∧
    (trespassByDenial true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 4 = ["אם", "באו", "תמימים", "יקרבו"]) ∧
    (offeredFromAbroad true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LesserSanctityAsProperty
