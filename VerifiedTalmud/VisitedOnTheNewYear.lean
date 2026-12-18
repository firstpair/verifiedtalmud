import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:15–17. Mar Zutra reads the days of Hannah’s pregnancy as at least two seasons and two days; a season is taken as three months. The first flag marks a word shared with Hannah’s verses and the second that those verses tie Hannah to the New Year. Remembering links Rachel and Hannah to the New Year; visiting links Hannah and Sarah. -/
namespace Talmud.VisitedOnTheNewYear
open Catalog

def paragraph15 : List String := ["אמר", "מר", "זוטרא", "אפילו", "למ\"ד", "יולדת", "לתשעה", "אינה", "יולדת", "למקוטעין", "יולדת", "לשבעה", "יולדת", "למקוטעין", "שנאמר", "(שמואל", "א", "א,", "כ)", "ויהי", "לתקופות", "הימים", "מיעוט", "תקופות", "שתים", "ומיעוט", "ימים", "שנים"]
def paragraph16 : List String := ["בראש", "השנה", "נפקדה", "שרה", "רחל", "וחנה", "מנלן", "א\"ר", "אלעזר", "אתיא", "פקידה", "פקידה", "אתיא", "זכירה", "זכירה", "כתיב", "ברחל", "(בראשית", "ל,", "כב)", "ויזכור", "אלהים", "את", "רחל", "וכתיב", "בחנה", "(שמואל", "א", "א,", "יט)", "ויזכרה", "ה'", "ואתיא", "זכירה", "זכירה", "מראש", "השנה", "דכתיב", "(ויקרא", "כג,", "כד)", "שבתון", "זכרון", "תרועה"]
def paragraph17 : List String := ["פקידה", "פקידה", "כתיב", "בחנה", "(שמואל", "א", "ב,", "כא)", "כי", "פקד", "ה'", "את", "חנה", "וכתיב", "בשרה", "(בראשית", "כא,", "א)", "וה'", "פקד", "את", "שרה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev monthsOf (seasons : Nat) : Nat := 3 * seasons
abbrev visitedOnNewYear (sharesWord linkedToNewYear : Bool) := sharesWord && linkedToNewYear

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 36).take 3 = ["אלעזר", "אתיא", "פקידה"]) else
  if p = «sarah» then decide ((words.drop 30).take 2 = ["נפקדה", "שרה"]) else
  if p = «rachel» then decide ((words.drop 50).take 2 = ["את", "רחל"]) else
  if p = «hannah» then decide ((words.drop 33).take 2 = ["וחנה", "מנלן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((paragraph15.drop 15).take 4 = ["(שמואל", "א", "א,", "כ)"]) else
  false

theorem textualCase (s : Nat) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rachel» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 22).take 6 = ["מיעוט", "תקופות", "שתים", "ומיעוט", "ימים", "שנים"]) ∧
    (monthsOf 2 = 6 ∧ monthsOf s = 3 * s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold monthsOf
  omega

theorem consequence (t : Bool) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rachel» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 72).take 4 = ["פקידה", "פקידה", "כתיב", "בחנה"]) ∧
    (visitedOnNewYear true t = t ∧ visitedOnNewYear false t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VisitedOnTheNewYear
