import VerifiedTalmud.Catalog
/-! 21a:3–4. Only if rising was not something he did beyond his duty. The challenge treats rising and the extra act alike. Since the extra act is not a duty, rising is not shown to be one. -/
namespace Talmud.RendingWhileStanding
open Catalog

def paragraph3 : List String := ["אמר", "רמי", "בר", "חמא", "מנין", "לקריעה", "שהיא", "מעומד", "שנאמר", "(איוב", "א,", "כ)", "ויקם", "איוב", "ויקרע", "דלמא", "מילתא", "יתירתא", "הוא", "דעבד", "דאי", "לא", "תימא", "הכי", "(איוב", "א,", "כ)", "ויגז", "את", "ראשו", "ה\"נ"]
def paragraph4 : List String := ["אלא", "מהכא", "(שמואל", "ב", "יג,", "לא)", "ויקם", "המלך", "ויקרע", "את", "בגדיו", "ודלמא", "מילתא", "יתירתא", "עביד", "דאי", "לא", "תימא", "הכי", "(שמואל", "ב", "יג,", "לא)", "וישכב", "ארצה", "ה\"נ"]

def words : List String := paragraph3 ++ paragraph4
abbrev binding (writtenInVerse beyondDuty : Bool) := writtenInVerse && !beyondDuty
abbrev alike (risingIsDuty extraActIsDuty : Bool) := risingIsDuty == extraActIsDuty

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «job-of-uz» then decide ((words.drop 12).take 3 = ["ויקם", "איוב", "ויקרע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 15).take 5 = ["דלמא", "מילתא", "יתירתא", "הוא", "דעבד"]) ∧
    (binding true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 37).take 5 = ["ויקם", "המלך", "ויקרע", "את", "בגדיו"]) ∧
    (alike r false = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RendingWhileStanding
