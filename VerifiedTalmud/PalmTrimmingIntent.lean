import VerifiedTalmud.Catalog
/-! 10b:10–12. A true flag marks trimming for the sake of the animal’s fodder. Take both sums in the same coin, as the story reports them. -/
namespace Talmud.PalmTrimmingIntent
open Catalog

def paragraph10 : List String := ["ואמר", "רבא", "האי", "מאן", "דפשח", "דיקלא", "אדעתא", "דחיותא", "שרי", "אדעתא", "דדיקלא", "אסיר", "היכי", "דמי", "שקיל", "כוליה", "מחד", "גיסא", "אדעתא", "דחיותא", "מהאי", "גיסא", "ומהאי", "גיסא", "אדעתא", "דדיקלא", "ואסיר"]
def paragraph11 : List String := ["ואמר", "רבא", "הני", "תמרי", "תוחלני", "מיגזרינהו", "שרי", "מייצינהו", "אסיר", "רב", "פפא", "אמר", "כיון", "דמתלעי", "כפרקמטיא", "האבד", "דמי", "ושרי"]
def paragraph12 : List String := ["ואמר", "רבא", "לפרקמטיא", "כל", "שהוא", "אסור", "א\"ר", "יוסי", "בר", "אבין", "ובדבר", "האבד", "מותר", "רבינא", "הוה", "ליה", "ההוא", "עיסקא", "דהוה", "מזדבן", "בשיתא", "אלפי", "שהייה", "לזבוניה", "בתר", "חולא", "דמועדא", "וזבניה", "בתריסר", "אלפי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permitted (forAnimal : Bool) := forAnimal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 37).take 1 = ["פפא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 52).take 3 = ["יוסי", "בר", "אבין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 6 = ["אדעתא", "דחיותא", "שרי", "אדעתא", "דדיקלא", "אסיר"]) ∧
    (permitted a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 63).take 4 = ["דהוה", "מזדבן", "בשיתא", "אלפי"] ∧
     (words.drop 72).take 3 = ["וזבניה", "בתריסר", "אלפי"]) ∧
    (a = 6000 → b = 12000 → b = 2 * a ∧ b - a = 6000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PalmTrimmingIntent
