import VerifiedTalmud.Catalog
/-! 111a:3–4. True records vinegar and false boiling water. The objection in which this report appears is attributed to Rav Ashi or to another sage. The reply reasons that what the liver emits it reabsorbs. The model keeps only that implication. -/
namespace Talmud.LiverScaldingMethods
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "רב", "אשי", "ואיתימא", "ר'", "שמואל", "מזרוקיניא", "ודלמא", "פי", "קנה", "חוץ", "לקדרה", "הוה", "אי", "נמי", "מיחלט", "הוה", "חליט", "ליה", "מעיקרא", "כי", "הא", "דרב", "הונא", "חלטי", "ליה", "בחלא", "ורב", "נחמן", "חלטי", "ליה", "ברותחין"]
def paragraph4 : List String := ["וסבר", "רב", "פפא", "קמיה", "דרבא", "למימר", "חלא", "אסיר", "אמר", "ליה", "אי", "חלא", "אסיר", "איהו", "נמי", "אסיר", "כי", "היכי", "דפליט", "הדר", "בלע"]

def words : List String := paragraph3 ++ paragraph4
abbrev scalds (p : Person) : Option Bool := if p = «rav-huna» then some true else if p = «rav-nachman-b-yaakov» then some false else none
abbrev consistent (vinegarForbidden liverForbidden : Bool) := !vinegarForbidden || liverForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 36).take 2 = ["קמיה", "דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 10 = ["דרב", "הונא", "חלטי", "ליה", "בחלא", "ורב", "נחמן", "חלטי", "ליה", "ברותחין"]) ∧
    (scalds «rav-huna» = some true ∧ scalds «rav-nachman-b-yaakov» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 11 = ["אי", "חלא", "אסיר", "איהו", "נמי", "אסיר", "כי", "היכי", "דפליט", "הדר", "בלע"]) ∧
    (consistent true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LiverScaldingMethods
