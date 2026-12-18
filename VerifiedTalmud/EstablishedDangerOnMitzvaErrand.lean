import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 39b:12–13. The first flag records the errand, the second an established danger such as a rickety ladder. The first flag records what he saw, the second that he read the verse as his daughter’s son Rabbi Yaakov did, of the world to come. Aḥer is Elisha ben Abuya. -/
namespace Talmud.EstablishedDangerOnMitzvaErrand
open Catalog

def paragraph12 : List String := ["והא", "אמר", "רבי", "אלעזר", "שלוחי", "מצוה", "אינן", "נזוקין", "לא", "בהליכתן", "ולא", "בחזירתן", "סולם", "רעוע", "הוה", "דקביע", "היזיקא", "וכל", "היכא", "דקביע", "היזיקא", "לא", "סמכינן", "אניסא", "דכתיב", "(שמואל", "א", "טז,", "ב)", "ויאמר", "שמואל", "איך", "אלך", "ושמע", "שאול", "והרגני"]
def paragraph13 : List String := ["אמר", "רב", "יוסף", "אילמלי", "דרשיה", "אחר", "להאי", "קרא", "כרבי", "יעקב", "בר", "ברתיה", "לא", "חטא", "ואחר", "מאי", "הוא", "איכא", "דאמרי", "כי", "האי", "גוונא", "חזא"]

def words : List String := paragraph12 ++ paragraph13
abbrev safe (onMitzvaErrand dangerEstablished : Bool) := onMitzvaErrand && !dangerEstablished
abbrev sinned (sawTheFall readAsGrandson : Bool) := sawTheFall && !readAsGrandson

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 36).take 4 = ["אמר", "רב", "יוסף", "אילמלי"]) else
  if p = «elisha-ben-abuya» then decide ((words.drop 40).take 2 = ["דרשיה", "אחר"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 29).take 2 = ["ויאמר", "שמואל"]) else
  if p = «king-saul» then decide ((words.drop 33).take 2 = ["ושמע", "שאול"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph12.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yaakov-grandson-of-aher» then decide ((paragraph13.drop 8).take 4 = ["כרבי", "יעקב", "בר", "ברתיה"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yaakov-grandson-of-aher» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 17).take 7 = ["וכל", "היכא", "דקביע", "היזיקא", "לא", "סמכינן", "אניסא"]) ∧
    (safe true d = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yaakov-grandson-of-aher» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 39).take 11 = ["אילמלי", "דרשיה", "אחר", "להאי", "קרא", "כרבי", "יעקב", "בר", "ברתיה", "לא", "חטא"]) ∧
    (sinned s true = false ∧ (sinned s false = true ↔ s = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EstablishedDangerOnMitzvaErrand
