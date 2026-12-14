import VerifiedTalmud.Catalog
/-! 19a:1–3. The first flag marks following the counsel of the generation of the dispersion, the second standing with the sinners of Sodom. Abraham did neither and is praised. The first flag marks one who repents, the second one who does so while still a man in his strength. Rav (reported by Amram, whose title is abbreviated and who is not modeled) calls happy one who repents while still a man; Rabbi Yehoshua ben Levi reads the verse as overcoming one’s inclination like a man. -/
namespace Talmud.AbrahamAndTheHappyMan
open Catalog

def paragraph1 : List String := ["אברהם", "אבינו", "שלא", "הלך", "בעצת", "אנשי", "דור", "הפלגה", "שרשעים", "היו", "שנאמר", "(בראשית", "יא,", "ד)", "הבה", "נבנה", "לנו", "עיר", "ובדרך", "חטאים", "לא", "עמד", "שלא", "עמד", "בעמידת", "סדום", "שחטאים", "היו", "שנאמר", "(בראשית", "יג,", "יג)", "ואנשי", "סדום", "רעים", "וחטאים", "לה'", "מאד"]
def paragraph2 : List String := ["ובמושב", "לצים", "לא", "ישב", "שלא", "ישב", "במושב", "אנשי", "פלשתים", "מפני", "שלצנים", "היו", "שנאמר", "(שופטים", "טז,", "כה)", "ויהי", "כטוב", "לבם", "ויאמרו", "קראו", "לשמשון", "וישחק", "לנו"]
def paragraph3 : List String := ["(תהלים", "קיב,", "א)", "אשרי", "איש", "ירא", "את", "ה'", "אשרי", "איש", "ולא", "אשרי", "אשה", "א\"ר", "עמרם", "אמר", "רב", "אשרי", "מי", "שעושה", "תשובה", "כשהוא", "איש", "ר'", "יהושע", "בן", "לוי", "אמר", "אשרי", "מי", "שמתגבר", "על", "יצרו", "כאיש"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev praised (followedWicked stoodWithSinners : Bool) := !followedWicked && !stoodWithSinners
abbrev happy (repents whileYoung : Bool) := repents && whileYoung

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 0).take 2 = ["אברהם", "אבינו"]) else
  if p = «samson» then decide ((words.drop 58).take 2 = ["קראו", "לשמשון"]) else
  if p = «rav» then decide ((words.drop 77).take 3 = ["אמר", "רב", "אשרי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 85).take 5 = ["ר'", "יהושע", "בן", "לוי", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «samson» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 6 = ["שלא", "הלך", "בעצת", "אנשי", "דור", "הפלגה"]) ∧
    (praised false false = true ∧ praised true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «samson» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 79).take 6 = ["אשרי", "מי", "שעושה", "תשובה", "כשהוא", "איש"]) ∧
    (happy true true = true ∧ happy r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbrahamAndTheHappyMan
