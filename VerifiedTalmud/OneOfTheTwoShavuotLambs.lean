import VerifiedTalmud.Catalog
/-! 16a:3–4. The flags mark Rabbi Meir’s view and intent in all the permitting factors. ר"מ is Rabbi Meir. He imposes karet; the Sages require intent in the whole of what permits. The flags mark intent about the lamb being slaughtered and intent about its fellow. Intent to eat its fellow tomorrow leaves both fit; intent about itself makes it piggul. -/
namespace Talmud.OneOfTheTwoShavuotLambs
open Catalog

def paragraph3 : List String := ["שחט", "אחד", "מן", "הכבשים", "לאכול", "ב'", "חלות", "למחר", "הקטיר", "אחד", "מן", "הבזיכין", "לאכול", "ב'", "סדרים", "למחר", "ר\"מ", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def paragraph4 : List String := ["שחט", "אחד", "מן", "הכבשים", "לאכול", "ממנו", "למחר", "הוא", "פיגול", "וחבירו", "כשר", "לאכול", "מחבירו", "למחר", "שניהם", "כשרים:"]

def words : List String := paragraph3 ++ paragraph4
abbrev karet (meirView allPermitters : Bool) : Bool := meirView || allPermitters
abbrev bothFit (intentForOwn intentForOther : Bool) : Bool := !intentForOwn && intentForOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["ר\"מ", "אומר", "פיגול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]) ∧
    (karet true a = true ∧ karet false false = false ∧ karet false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 4 = ["לאכול", "מחבירו", "למחר", "שניהם"]) ∧
    (bothFit false true = true ∧ bothFit true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OneOfTheTwoShavuotLambs
