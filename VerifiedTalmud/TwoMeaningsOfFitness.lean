import VerifiedTalmud.Catalog
/-! 44b:7, 44b:10, 44b:11, 44b:12. Read the first as priestly eligibility of the woman and the second as permission for the child to enter the congregation. Compare a stronger reading also demanding priestly eligibility of the child. The preceding clause can reject both subjects under separate tests. Switching the verdicts to positive need not make those tests identical. Under separate tests mixed outcomes are also logically possible. Compare two proposed restrictions of the verse to different subjects. Excluding the co-wife alone puts no further condition on the child in this reading. Here the widow herself acquires a disqualification. Where that feature is essential, a target lacking it fails the test even if the prohibition has wider reach. Rav Yosef’s subsequent report in the name of Rabbi Shimon son of Rabbi changes the case under discussion. -/
namespace Talmud.TwoMeaningsOfFitness
open Catalog

def paragraph7 : List String := ["ומדהיא", "לכהונה", "ולדה", "נמי", "לכהונה", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph10 : List String := ["ומדרישא", "הא", "כדאיתא", "והא", "כדאיתא", "סיפא", "נמי", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph11 : List String := ["והיא", "תועבה", "נמי", "היא", "תועבה", "ואין", "צרתה", "תועבה", "אבל", "בניה", "תועבין"]
def paragraph12 : List String := ["אלא", "אלמנה", "קשיא", "מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת"]
def context44bp9 : List String := ["וולדה", "פסול", "למאן", "אילימא", "לכהונה", "הא", "לקהל", "כשר", "האמר", "רבי", "עקיבא", "הולד", "ממזר", "אלא", "פשיטא", "לקהל"]
def context44bp5 : List String := ["ועוד", "תניא", "המחזיר", "גרושתו", "והנושא", "חלוצתו", "והנושא", "קרובת", "חלוצתו", "ר\"ע", "אומר", "אין", "לו", "בה", "קדושין", "ואינה", "צריכה", "הימנו", "גט", "והיא", "פסולה", "וולדה", "פסול", "וכופין", "אותו", "להוציא", "וחכ\"א", "יש", "לו", "בה", "קדושין", "וצריכה", "הימנו", "גט", "והיא", "כשרה", "וולדה", "כשר"]
def context44bp4 : List String := ["ועוד", "היא", "תועבה", "כתיב", "ואין", "בניה", "תועבין"]
def context44bp13 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "אמר", "רב", "יוסף", "אמר", "ר'", "שמעון", "ברבי", "הכל", "מודים", "בבא", "על", "חייבי", "כריתות", "שהולד", "פגום", "מאן", "הכל", "מודים", "רבי", "יהושע", "דאע\"ג", "דאמר", "ר'", "יהושע", "אין", "ממזר", "מחייבי", "כריתות", "נהי", "דממזר", "לא", "הוי", "פגום", "מיהא", "הוי"]
def words : List String := paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12

def report (priestMother congregationChild : Bool) :=
  priestMother && congregationChild

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context44bp9.drop 9).take 2 = ["רבי", "עקיבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context44bp13.drop 5).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context44bp13.drop 10).take 2 = ["שמעון", "ברבי"]) else
  false

theorem separateStandards (m c p : Bool) :
    ((context44bp5.drop 34).take 4 = ["והיא", "כשרה", "וולדה", "כשר"] ∧
     (words.drop 7).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    (report m c ≠ (report m c && p) ↔ m = true ∧ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> cases p <;> decide

theorem theParallelClause (m c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 5 = ["ומדרישא", "הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    ((report m c || report (!m) (!c)) = false ↔ m ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem whichException (coWife child : Bool) :
    ((context44bp4.drop 4).take 3 = ["ואין", "בניה", "תועבין"] ∧
     (words.drop 27).take 6 = ["ואין", "צרתה", "תועבה", "אבל", "בניה", "תועבין"]) ∧
    ((!coWife && child) = true ↔ coWife = false ∧ child = true) := by
  refine ⟨by decide, ?_⟩
  cases coWife <;> cases child <;> decide

theorem theRemainingObjection (wider sameEffect : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 36).take 6 = ["מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת"]) ∧
    ((wider && sameEffect) ≠ wider ↔ wider = true ∧ sameEffect = false) := by
  refine ⟨by decide, ?_⟩
  cases wider <;> cases sameEffect <;> decide

end Talmud.TwoMeaningsOfFitness
