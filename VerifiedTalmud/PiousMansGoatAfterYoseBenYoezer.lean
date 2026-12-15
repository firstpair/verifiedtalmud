import VerifiedTalmud.Catalog
/-! 15b:19–20. The flags mark small cattle and raising it in Eretz Yisrael. The Sages forbade raising small cattle in Eretz Yisrael; his only sin was keeping the goat for its milk. The flags mark a leader who lived after Yosef ben Yoezer of Tzereida and a flaw found in him. The pious man is Rabbi Yehuda ben Bava or Rabbi Yehuda bar Ilai, generations later, so a flaw in him is consistent. Yosef ben Yoezer of Tzereida is taken to be Yose ben Yoezer of Tzereida, the catalog spelling. -/
namespace Talmud.PiousMansGoatAfterYoseBenYoezer
open Catalog

def paragraph19 : List String := ["ואף", "הוא", "בשעת", "מיתתו", "אמר", "יודע", "אני", "בעצמי", "שאין", "בי", "עון", "אלא", "של", "אותה", "העז", "בלבד", "שעברתי", "על", "דברי", "חבירי", "שהרי", "אמרו", "חכמים", "אין", "מגדלין", "בהמה", "דקה", "בארץ", "ישראל"]
def paragraph20 : List String := ["וקי\"ל", "כל", "היכא", "דאמר", "מעשה", "בחסיד", "אחד", "או", "ר'", "יהודה", "בן", "בבא", "או", "ר'", "יהודה", "בר", "אילעאי", "ורבנן", "בתר", "יוסף", "בן", "יועזר", "איש", "צרידה", "דרי", "דרי", "הוו"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayRaise (smallCattle inIsrael : Bool) := !(smallCattle && inIsrael)
abbrev noContradiction (afterYoseBenYoezer flawed : Bool) := !flawed || afterYoseBenYoezer

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 48).take 3 = ["יוסף", "בן", "יועזר"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 37).take 4 = ["ר'", "יהודה", "בן", "בבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 4 = ["ר'", "יהודה", "בר", "אילעאי"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 6 = ["אין", "מגדלין", "בהמה", "דקה", "בארץ", "ישראל"]) ∧
    (mayRaise true true = false ∧ mayRaise false i = true ∧ mayRaise s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (a f : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 10 = ["ורבנן", "בתר", "יוסף", "בן", "יועזר", "איש", "צרידה", "דרי", "דרי", "הוו"]) ∧
    (noContradiction true f = true ∧ noContradiction false true = false ∧ noContradiction a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.PiousMansGoatAfterYoseBenYoezer
