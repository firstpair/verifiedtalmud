import VerifiedTalmud.Catalog
/-! 105a:3–4. The flag marks a bearer who has passed outside the wall of the Temple court. Rabbi Elazar, who asks, is taken as the amora ben Pedat. They do not until they too have gone out, which is the basis of the proof. -/
namespace Talmud.CarriedBullsLeaveTheCourt
open Catalog

def paragraph3 : List String := ["בעי", "רבי", "אלעזר", "פרים", "ושעירים", "הנשרפים", "שיצאו", "וחזרו", "מהו", "מי", "אמרינן", "כיון", "דנפקי", "להו", "איטמו", "להו", "או", "דלמא", "כיון", "דהדור", "הדור"]
def paragraph4 : List String := ["אמר", "ר'", "אבא", "בר", "ממל", "ת\"ש", "היו", "סובלין", "אותן", "במוטות", "הראשונים", "יצאו", "חוץ", "לחומת", "העזרה", "והאחרונים", "לא", "יצאו", "הראשונים", "שיצאו", "חוץ", "לחומת", "העזרה", "מטמאין", "בגדים", "והאחרונים", "אין", "מטמאין", "בגדים", "עד", "שיצאו", "ואי", "ס\"ד", "כיון", "דנפקי", "להו", "איטמו", "הנך", "דאיכא", "גואי", "ליטמא"]

def words : List String := paragraph3 ++ paragraph4
abbrev defilesGarments (leftCourt : Bool) := leftCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 23).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 39).take 7 = ["הראשונים", "שיצאו", "חוץ", "לחומת", "העזרה", "מטמאין", "בגדים"]) ∧
    (defilesGarments o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 46).take 6 = ["והאחרונים", "אין", "מטמאין", "בגדים", "עד", "שיצאו"]) ∧
    (defilesGarments false = false ∧ defilesGarments true ≠ defilesGarments false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CarriedBullsLeaveTheCourt
