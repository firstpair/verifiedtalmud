import VerifiedTalmud.Catalog
/-! 70b:1–3. A true flag marks a clean species. A true value means the shepherd remains pure. Rav Ḥisda gives the argument for the clean species. The verse extends it to the unclean. -/
namespace Talmud.DeadFetusTouchedByShepherd
open Catalog

def paragraph1 : List String := ["מתני׳", "בהמה", "שמת", "עוברה", "בתוך", "מעיה", "והושיט", "הרועה", "את", "ידו", "ונגע", "בו", "בין", "בבהמה", "טמאה", "בין", "בבהמה", "טהורה", "טהור", "ר'", "יוסי", "הגלילי", "אומר", "בטמאה", "טמא", "ובטהורה", "טהור:"]
def paragraph2 : List String := ["גמ׳", "מאי", "טעמא", "דתנא", "קמא", "אמר", "רב", "חסדא", "קל", "וחומר", "אם", "הועילה", "אמו", "להתירו", "באכילה", "לא", "תועיל", "לו", "לטהוריה", "מידי", "נבלה"]
def paragraph3 : List String := ["אשכחן", "בהמה", "טהורה", "בהמה", "טמאה", "מנלן", "אמר", "קרא", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "זו", "בהמה", "טמאה", "אשר", "היא", "לכם", "לאכלה", "זו", "בהמה", "טהורה", "איתקש", "בהמה", "טמאה", "לבהמה", "טהורה", "מה", "בהמה", "טהורה", "עוברה", "טהור", "אף", "בהמה", "טמאה", "עוברה", "טהור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev firstPure (_cleanSpecies : Bool) := true
abbrev galileanPure (cleanSpecies : Bool) := cleanSpecies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 20).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rav-chisda» then decide ((words.drop 34).take 1 = ["חסדא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 7 = ["בין", "בבהמה", "טמאה", "בין", "בבהמה", "טהורה", "טהור"] ∧
     (words.drop 23).take 4 = ["בטמאה", "טמא", "ובטהורה", "טהור:"]) ∧
    (firstPure c ≠ galileanPure c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 78).take 10 = ["מה", "בהמה", "טהורה", "עוברה", "טהור", "אף", "בהמה", "טמאה", "עוברה", "טהור"]) ∧
    (firstPure a = firstPure b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DeadFetusTouchedByShepherd
