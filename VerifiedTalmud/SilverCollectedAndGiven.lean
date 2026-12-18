import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5a:10–11. The collection came to two hundred and one talents and eleven maneh. The question is put about Moses. Kontrokos addresses Rabban Yohanan ben Zakkai at 5a:8. The questioner’s point is that not even a full half was handed over. -/
namespace Talmud.SilverCollectedAndGiven
open Catalog

def paragraph10 : List String := ["ועוד", "שאלו", "בגיבוי", "כסף", "אתה", "מוצא", "מאתים", "ואחת", "ככר", "ואחת", "עשרה", "מנה", "דכתיב", "(שמות", "לח,", "כו)", "בקע", "לגלגלת", "מחצית", "השקל", "בשקל", "הקדש", "וגו'"]
def paragraph11 : List String := ["ובנתינת", "הכסף", "אתה", "מוצא", "מאת", "ככר", "דכתיב", "(שמות", "לח,", "כז)", "ויהי", "מאת", "ככר", "הכסף", "לצקת", "וגו'", "משה", "רבכם", "גנב", "היה", "או", "קוביוסטוס", "היה", "או", "אינו", "בקי", "בחשבונות", "נתן", "מחצה", "ונטל", "מחצה", "ומחצה", "שלם", "לא", "החזיר"]

def words : List String := paragraph10 ++ paragraph11
abbrev gap (collected handed : Nat) : Nat := collected - handed
abbrev fullHalfGiven (collected handed : Nat) : Prop := collected ≤ 2 * handed

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 39).take 2 = ["משה", "רבכם"]) else
  false

def attribution8 : List String := ["שאל", "קונטרוקוס", "השר", "את", "רבן", "יוחנן", "בן", "זכאי", "בפרטן", "של", "לוים", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "בכללן", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "להיכן", "הלכו"]

def participant (p : Person) : Bool :=
  if p = «kontrokos-the-officer» then decide ((attribution8.drop 1).take 2 = ["קונטרוקוס", "השר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((attribution8.drop 4).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase  :
    (participant «kontrokos-the-officer» = true ∧
     participant «rabban-yochanan-b-zakkai» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 2).take 10 = ["בגיבוי", "כסף", "אתה", "מוצא", "מאתים", "ואחת", "ככר", "ואחת", "עשרה", "מנה"]) ∧
    (gap 201 100 = 101)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «kontrokos-the-officer» = true ∧
     participant «rabban-yochanan-b-zakkai» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 50).take 8 = ["נתן", "מחצה", "ונטל", "מחצה", "ומחצה", "שלם", "לא", "החזיר"]) ∧
    (¬ fullHalfGiven 201 100)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilverCollectedAndGiven
