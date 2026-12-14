import VerifiedTalmud.Catalog
/-! 26b:7–8. The flags mark a sale, a gift, and benefit to the giver. One would not give without benefit, so a gift counts as a sale; the other holds a gift alone does not remove sanctity. Four articles of mitzva may be thrown out: sukka, lulav, shofar, tzitzit; seven articles of holiness are interred: cases, scrolls, tefillin, mezuzot, the Torah case, the tefillin bag, and straps. -/
namespace Talmud.GivingAwayASynagogue
open Catalog

def paragraph7 : List String := ["מתנה", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי", "מאן", "דאסר", "בהאי", "תפקע", "קדושתה", "ומאן", "דשרי", "אי", "לאו", "דהוה", "ליה", "הנאה", "מיניה", "לא", "הוה", "יהיב", "ליה", "הדר", "הוה", "ליה", "מתנה", "כזביני"]
def paragraph8 : List String := ["ת\"ר", "תשמישי", "מצוה", "נזרקין", "תשמישי", "קדושה", "נגנזין", "ואלו", "הן", "תשמישי", "מצוה", "סוכה", "לולב", "שופר", "ציצית", "ואלו", "הן", "תשמישי", "קדושה", "דלוסקמי", "ספרים", "תפילין", "ומזוזות", "ותיק", "של", "ס\"ת", "ונרתיק", "של", "תפילין", "ורצועותיהן"]

def words : List String := paragraph7 ++ paragraph8
abbrev losesSanctity (sold gift giverBenefits : Bool) : Bool := sold || (gift && giverBenefits)
abbrev articles (mitzva holiness : Nat) : Nat := mitzva + holiness

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 2).take 3 = ["בה", "רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((words.drop 5).take 2 = ["ורבינא", "חד"]) else
  false

theorem textualCase (g b : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 17).take 10 = ["אי", "לאו", "דהוה", "ליה", "הנאה", "מיניה", "לא", "הוה", "יהיב", "ליה"]) ∧
    (losesSanctity false true b = b ∧ losesSanctity true g b = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

theorem consequence (m h : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 39).take 8 = ["ואלו", "הן", "תשמישי", "מצוה", "סוכה", "לולב", "שופר", "ציצית"]) ∧
    (m = 4 → h = 7 → articles m h = 11) := by
  refine ⟨by decide, ?_⟩
  unfold articles
  omega

end Talmud.GivingAwayASynagogue
