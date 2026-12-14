import VerifiedTalmud.Catalog
/-! 67b:5–6. The first flag says the poor man was used to rich food, the second that he was given plain food instead. The man used to fat meat and aged wine ate lentils with Rabbi Neḥemya and died. Rava questioned a man used to fattened chicken and aged wine; the man answered that he ate from God’s provision, and Rava gave way. Given what he is used to, he is sustained whatever his habits. -/
namespace Talmud.LentilsForThePoorOfNobleHabits
open Catalog

def paragraph5 : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "נחמיה", "אמר", "ליה", "במה", "אתה", "סועד", "א\"ל", "בבשר", "שמן", "ויין", "ישן", "רצונך", "שתגלגל", "עמי", "בעדשים", "גלגל", "עמו", "בעדשים", "ומת", "אמר", "אוי", "לו", "לזה", "שהרגו", "נחמיה", "אדרבה", "אוי", "לו", "לנחמיה", "שהרגו", "לזה", "מיבעי", "ליה", "אלא", "איהו", "הוא", "דלא", "איבעי", "ליה", "לפנוקי", "נפשיה", "כולי", "האי"]
def paragraph6 : List String := ["ההוא", "דאתא", "לקמיה", "דרבא", "אמר", "לו", "במה", "אתה", "סועד", "אמר", "לו", "בתרנגולת", "פטומה", "ויין", "ישן", "אמר", "ליה", "ולא", "חיישת", "לדוחקא", "דציבורא", "א\"ל", "אטו", "מדידהו", "קאכילנא", "מדרחמנא", "קאכילנא", "דתנינא", "(תהלים", "קמה,", "טו)", "עיני", "כל", "אליך", "ישברו", "ואתה", "נותן", "להם", "את", "אכלם", "בעתו", "בעתם", "לא", "נאמר", "אלא", "בעתו", "מלמד", "שכל", "אחד", "ואחד", "נותן", "הקב\"ה", "פרנסתו", "בעתו"]

def words : List String := paragraph5 ++ paragraph6
abbrev survives (accustomedRich givenPlain : Bool) : Bool := !(accustomedRich && givenPlain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 3).take 2 = ["דרבי", "נחמיה"]) else
  if p = «rava» then decide ((words.drop 50).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["אוי", "לו", "לזה", "שהרגו", "נחמיה"]) ∧
    (survives true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 64).take 4 = ["ולא", "חיישת", "לדוחקא", "דציבורא"]) ∧
    (survives a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LentilsForThePoorOfNobleHabits
