import VerifiedTalmud.Catalog
/-! 73b:6–7. The flags mark that his body is impure and that he has bathed and the sun has set. The verse says explicitly that he may not eat of the holy things unless he bathed his flesh in water. The flags mark that the food is a redeemed consecrated animal and that it is tithe that is itself impure. The school of Rabbi Yishmael teaches that the pure and the impure eat the redeemed animal together; the verse says “you may not eat within your gates” of tithe that is itself impure. -/
namespace Talmud.ImpureTitheWithinYourGates
open Catalog

def paragraph6 : List String := ["והיכא", "מוזהר", "על", "אכילתו", "איני", "יודע", "טומאת", "הגוף", "בהדיא", "כתיב", "ביה", "(ויקרא", "כב,", "ו)", "נפש", "אשר", "תגע", "בו", "וטמאה", "עד", "הערב", "ולא", "יאכל", "מן", "הקדשים", "כי", "אם", "רחץ", "בשרו", "במים"]
def paragraph7 : List String := ["הכי", "קמיבעיא", "ליה", "טומאת", "עצמו", "מנין", "ת\"ל", "לא", "תוכל", "לאכול", "בשעריך", "מעשר", "דגנך", "ולהלן", "הוא", "אומר", "(דברים", "טו,", "כב)", "בשעריך", "תאכלנו", "הטמא", "והטהור", "יחדו", "כצבי", "וכאיל", "ותנא", "דבי", "רבי", "ישמעאל", "אפי'", "טמא", "וטהור", "אוכלין", "על", "שולחן", "אחד", "בקערה", "אחת", "ואינן", "חוששין", "וקאמר", "רחמנא", "ההוא", "דאמרי", "לך", "התם", "בשעריך", "תאכלנו", "הכא", "לא", "תיכול:"]

def words : List String := paragraph6 ++ paragraph7
abbrev bodyBarred (bodyImpure washed : Bool) : Bool := bodyImpure && !washed
abbrev eatTogether (consecrated titheItselfImpure : Bool) : Bool := consecrated && !titheItselfImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 58).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 5 = ["טומאת", "הגוף", "בהדיא", "כתיב", "ביה"]) ∧
    (bodyBarred b w = true ↔ b = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (c t : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 61).take 10 = ["טמא", "וטהור", "אוכלין", "על", "שולחן", "אחד", "בקערה", "אחת", "ואינן", "חוששין"]) ∧
    (eatTogether c t = true ↔ c = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.ImpureTitheWithinYourGates
