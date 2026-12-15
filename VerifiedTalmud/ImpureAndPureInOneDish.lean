import VerifiedTalmud.Catalog
/-! 19b:5–7. The flags mark impurity and second-tithe produce. “You may not eat within your gates” is contrasted with the firstborn that the impure and pure eat alike: second tithe is forbidden to one who is impure. The school of Rabbi Yishmael teaches that the impure and the pure may eat it in one dish; the permission there marks the prohibition here. -/
namespace Talmud.ImpureAndPureInOneDish
open Catalog

def paragraph5 : List String := ["טומאת", "הגוף", "בהדיא", "כתיב", "(ויקרא", "כב,", "ו)", "נפש", "אשר", "תגע", "בו", "וטמאה", "עד", "הערב", "ולא", "יאכל", "מן", "הקדשים", "וגו'", "אלא", "טומאת", "עצמו", "מנין"]
def paragraph6 : List String := ["דכתיב", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "ולהלן", "הוא", "אומר", "(דברים", "טו,", "כב)", "בשעריך", "תאכלנו", "הטמא", "והטהור"]
def paragraph7 : List String := ["ותניא", "דבי", "רבי", "ישמעאל", "אפילו", "טמא", "וטהור", "אוכלין", "בקערה", "אחת", "ואין", "חוששין", "וקאמר", "רחמנא", "היאך", "טמא", "דשרי", "לך", "גבי", "טהור", "התם", "הכא", "לא", "תיכול"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayEat (impure secondTithe : Bool) : Bool := !impure || !secondTithe
abbrev school : Person := «rabbi-yishmael-b-elisha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 43).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 4 = ["לא", "תוכל", "לאכול", "בשעריך"]) ∧
    (mayEat true true = false ∧ mayEat false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 46).take 5 = ["טמא", "וטהור", "אוכלין", "בקערה", "אחת"]) ∧
    (school = «rabbi-yishmael-b-elisha» ∧ mayEat true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureAndPureInOneDish
