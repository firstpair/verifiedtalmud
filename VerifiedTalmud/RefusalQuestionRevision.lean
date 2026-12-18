import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RefusalQuestionRevision
open Catalog
set_option autoImplicit false

def objection (p : Person) (h l q : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((h → l) ∧ (q → ¬l))

def attribution11 : List String := ["מאן", "תנא", "אמר", "רב", "יהודה", "אמר", "רב", "מאי", "דכתיב", "(איכה", "ה,", "ד)", "מימינו", "בכסף", "שתינו", "עצינו", "במחיר", "יבאו", "בשעת", "הסכנה", "נתבקשה", "הלכה", "זו", "הרי", "שיצאה", "מראשון", "בגט", "ומשני", "במיאון", "מהו", "שתחזור", "לראשון"]
def attribution12 : List String := ["שכרו", "אדם", "אחד", "בארבע", "מאות", "זוז", "ושאלו", "את", "ר'", "עקיבא", "בבית", "האסורין", "ואסר", "את", "רבי", "יהודה", "בן", "בתירה", "בנציבין", "ואסר"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((attribution11.drop 5).take 3 = ["אמר", "רב", "מאי"]) else
  if p = «rabbi-akiva» then decide ((attribution12.drop 7).take 3 = ["את", "ר'", "עקיבא"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((attribution12.drop 13).take 5 = ["את", "רבי", "יהודה", "בן", "בתירה"]) else
  false

theorem unnecessary (h l q : Prop) (x : objection «rabbi-yishmael-b-yose» h l q) (k : h) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (l ∧ ¬q) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

theorem constraint (h l q : Prop) (x : objection «rabbi-yishmael-b-yose» h l q) (k : q) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    (¬h ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.RefusalQuestionRevision
