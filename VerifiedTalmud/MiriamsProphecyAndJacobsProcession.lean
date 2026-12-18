import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:1–2. The flags record that Moses was born and that he was cast into the river. At his birth the prophecy seemed fulfilled; when he was cast out, it seemed lost. The first flag says this is the journey up, the second that the group named first is Joseph’s household. On the way up Pharaoh’s servants are named first; on the way back, Joseph and his brothers. -/
namespace Talmud.MiriamsProphecyAndJacobsProcession
open Catalog

def paragraph1 : List String := ["ואומרת", "עתידה", "אמי", "שתלד", "בן", "שמושיע", "את", "ישראל", "וכיון", "שנולד", "משה", "נתמלא", "כל", "הבית", "כולה", "אור", "עמד", "אביה", "ונשקה", "על", "ראשה", "אמר", "לה", "בתי", "נתקיימה", "נבואתיך", "וכיון", "שהטילוהו", "ליאור", "עמד", "אביה", "וטפחה", "על", "ראשה", "אמר", "לה", "בתי", "היכן", "נבואתיך", "והיינו", "דכתיב", "(שמות", "ב,", "ד)", "ותתצב", "אחותו", "מרחוק", "לדעה", "מה", "יעשה", "לו", "לידע", "מה", "יהא", "בסוף", "נבואתה"]
def paragraph2 : List String := ["יוסף", "זכה", "וכו'", "מאי", "שנא", "מעיקרא", "דכתיב", "(בראשית", "נ,", "ז)", "ויעל", "יוסף", "לקבור", "את", "אביו", "ויעלו", "אתו", "כל", "עבדי", "פרעה", "וגו'", "והדר", "(בראשית", "נ,", "ח)", "וכל", "בית", "יוסף", "ואחיו", "ובית", "אביו", "ומאי", "שנא", "לבסוף", "דכתיב", "(בראשית", "נ,", "יד)", "וישב", "יוסף", "מצרימה", "הוא", "ואחיו", "והדר", "וכל", "העולים", "אתו", "לקבור", "את", "אביו"]

def words : List String := paragraph1 ++ paragraph2
abbrev prophecyStands (born cast : Bool) := born && !cast
abbrev egyptiansFirst (atStart josephHouse : Bool) := atStart != josephHouse

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 9).take 2 = ["שנולד", "משה"]) else
  if p = «joseph» then decide ((words.drop 66).take 3 = ["ויעל", "יוסף", "לקבור"]) else
  false


def participant (p : Person) : Bool :=
  if p = «miriam» then decide ((paragraph1.drop 45).take 1 = ["אחותו"]) else
  if p = «yokheved» then decide ((paragraph1.drop 2).take 1 = ["אמי"]) else
  if p = «amram» then decide ((paragraph1.drop 17).take 2 = ["אביה", "ונשקה"]) else
  if p = «jacob» then decide ((paragraph2.drop 12).take 4 = ["לקבור", "את", "אביו", "ויעלו"]) else
  if p = «pharaoh» then decide ((paragraph2.drop 19).take 1 = ["פרעה"]) else
  false

theorem textualCase (c : Bool) :
    (participant «miriam» = true ∧
     participant «yokheved» = true ∧
     participant «amram» = true ∧
     participant «jacob» = true ∧
     participant «pharaoh» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 23).take 3 = ["בתי", "נתקיימה", "נבואתיך"]) ∧
    (prophecyStands true c = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s j : Bool) :
    (participant «miriam» = true ∧
     participant «yokheved» = true ∧
     participant «amram» = true ∧
     participant «jacob» = true ∧
     participant «pharaoh» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 71).take 5 = ["ויעלו", "אתו", "כל", "עבדי", "פרעה"]) ∧
    (egyptiansFirst s j = true ↔ (s = true ∧ j = false) ∨ (s = false ∧ j = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.MiriamsProphecyAndJacobsProcession
