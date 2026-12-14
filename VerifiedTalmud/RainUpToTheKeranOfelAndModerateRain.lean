import VerifiedTalmud.Catalog
/-! 22b:17–19. Enough that a man standing on the hill Keren Ofel can splash his feet in the water; the second flag marks that. Rabbah bar bar Ḥana describes the hill’s height next. Too much rain blurs the soil and it bears no fruit; the first flag marks excess. -/
namespace Talmud.RainUpToTheKeranOfelAndModerateRain
open Catalog

def paragraph17 : List String := ["שאלו", "את", "ר'", "אליעזר", "עד", "היכן", "גשמים", "יורדין", "ויתפללו", "שלא", "ירדו", "אמר", "להם", "כדי", "שיעמוד", "אדם", "בקרן", "אפל", "וישכשך", "רגליו", "במים", "והתניא", "ידיו", "רגליו", "כידיו", "קאמינא"]
def paragraph18 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזיא", "לי", "קרן", "אפל", "דקם", "ההוא", "טייעא", "כי", "רכיב", "גמלא", "ונקיט", "רומחא", "בידיה", "מתחזי", "איניבא"]
def paragraph19 : List String := ["ת\"ר", "(ויקרא", "כו,", "ד)", "ונתתי", "גשמיכם", "בעתם", "לא", "שכורה", "ולא", "צמאה", "אלא", "בינונית", "שכל", "זמן", "שהגשמים", "מרובין", "מטשטשין", "את", "הארץ", "ואינה", "מוציאה", "פירות", "דבר", "אחר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev prayToStop (standingInKeren waterOnFeet : Bool) := standingInKeren && waterOnFeet
abbrev fruitful (excessive scarce : Bool) := !excessive && !scarce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 3 = ["אליעזר", "עד", "היכן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 27).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 8 = ["כדי", "שיעמוד", "אדם", "בקרן", "אפל", "וישכשך", "רגליו", "במים"]) ∧
    (prayToStop true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 60).take 10 = ["שכל", "זמן", "שהגשמים", "מרובין", "מטשטשין", "את", "הארץ", "ואינה", "מוציאה", "פירות"]) ∧
    (fruitful true s = false ∧ fruitful false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RainUpToTheKeranOfelAndModerateRain
