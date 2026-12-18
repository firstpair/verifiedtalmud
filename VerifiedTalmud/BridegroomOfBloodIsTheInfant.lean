import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 32a:1–2. The first flag marks that he dealt with the lodging first; the second that he circumcised his son at once. Rabban Shimon ben Gamliel reads the bridegroom as the infant, so that the infant and not Moses was in danger. The model returns Moses only on the other reading. The speaker is taken as the second Rabban Shimon ben Gamliel, who appears with the sages of Usha in this teaching. -/
namespace Talmud.BridegroomOfBloodIsTheInfant
open Catalog

def paragraph1 : List String := ["מפני", "שנתעסק", "במלון", "תחילה", "שנאמר", "ויהי", "בדרך", "במלון", "(שמות", "ד,", "כד)"]
def paragraph2 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "למשה", "רבינו", "ביקש", "שטן", "להרוג", "אלא", "לאותו", "תינוק", "שנאמר", "כי", "חתן", "דמים", "אתה", "לי", "(שמות", "ד", "כה)", "צא", "וראה", "מי", "קרוי", "חתן", "הוי", "אומר", "זה", "התינוק"]

def words : List String := paragraph1 ++ paragraph2
abbrev punished (lodgingFirst circumcisedAtOnce : Bool) := lodgingFirst && !circumcisedAtOnce
abbrev target (infantIsBridegroom : Bool) : Option Person := if infantIsBridegroom then none else some «moses»

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «moses» then decide ((words.drop 17).take 2 = ["למשה", "רבינו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «satan» then decide ((paragraph2.drop 9).take 1 = ["שטן"]) else
  false

theorem textualCase (c : Bool) :
    (participant «satan» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 3 = ["שנתעסק", "במלון", "תחילה"]) ∧
    (punished true c = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (participant «satan» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 16).take 9 = ["לא", "למשה", "רבינו", "ביקש", "שטן", "להרוג", "אלא", "לאותו", "תינוק"] ∧
     (words.drop 41).take 2 = ["זה", "התינוק"]) ∧
    (target false = some «moses» ∧ target true = none)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BridegroomOfBloodIsTheInfant
