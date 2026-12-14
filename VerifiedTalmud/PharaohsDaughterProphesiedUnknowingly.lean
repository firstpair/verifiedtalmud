import VerifiedTalmud.Catalog
/-! 12b:10–12. The flags mark that she saw him and that he was circumcised. The flags mark that this child is cast into the water and that others are cast; her word “this” meant the decree would end with him. -/
namespace Talmud.PharaohsDaughterProphesiedUnknowingly
open Catalog

def paragraph10 : List String := ["ותחמול", "עליו", "ותאמר", "מילדי", "העברים", "זה", "מנא", "ידעה", "א\"ר", "יוסי", "ברבי", "חנינא", "שראתה", "אותו", "מהול"]
def paragraph11 : List String := ["זה", "א\"ר", "יוחנן", "מלמד", "שנתנבאה", "שלא", "מדעתה", "זה", "נופל", "ואין", "אחר", "נופל"]
def paragraph12 : List String := ["והיינו", "דאמר", "רבי", "אלעזר", "מאי", "דכתיב", "(ישעיהו", "ח,", "יט)", "וכי", "יאמרו", "אליכם", "דרשו", "אל", "האובות", "ואל", "הידעונים", "המצפצפים", "והמהגים", "צופין", "ואינם", "יודעין", "מה", "צופין", "מהגים", "ואינן", "יודעים", "מה", "מהגים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev knowsHebrew (sawHim circumcised : Bool) := sawHim && circumcised
abbrev decreeEnds (thisFalls othersFall : Bool) := thisFalls && !othersFall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 3 = ["א\"ר", "יוחנן", "מלמד"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 3 = ["רבי", "אלעזר", "מאי"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 3 = ["שראתה", "אותו", "מהול"]) ∧
    (knowsHebrew s c = true ↔ (s = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 5 = ["זה", "נופל", "ואין", "אחר", "נופל"]) ∧
    (decreeEnds true o = !o ∧ decreeEnds false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PharaohsDaughterProphesiedUnknowingly
