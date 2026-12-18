import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 103b:21–22. The flags mark the older son and fitness for office. The younger son, Rabbi Shimon, received the orders of wisdom, not the office of Nasi. Rabban Gamliel, the older son, received the procedures of the office of Nasi, being fit for it; Rabbi Shimon is the son of Rabbi and Rabban Gamliel the third of that name. -/
namespace Talmud.WisdomToOneSonOfficeToTheOther
open Catalog

def paragraph21 : List String := ["אמר", "להן", "לבני", "קטן", "אני", "צריך", "נכנס", "ר'", "שמעון", "אצלו", "מסר", "לו", "סדרי", "חכמה"]
def paragraph22 : List String := ["אמר", "להן", "לבני", "גדול", "אני", "צריך", "נכנס", "רבן", "גמליאל", "אצלו", "ומסר", "לו", "סדרי", "נשיאות", "אמר", "לו", "בני", "נהוג", "נשיאותך", "ברמים", "זרוק", "מרה", "בתלמידים"]

def words : List String := paragraph21 ++ paragraph22
abbrev getsOffice (older fit : Bool) : Bool := older && fit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 8).take 2 = ["שמעון", "אצלו"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((words.drop 21).take 2 = ["רבן", "גמליאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((paragraph21.drop 0).take 4 = ["אמר", "להן", "לבני", "קטן"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabi» = true) ∧
    ((inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 10).take 4 = ["מסר", "לו", "סדרי", "חכמה"]) ∧
    (getsOffice false f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (participant «rabi» = true) ∧
    ((inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 24).take 4 = ["ומסר", "לו", "סדרי", "נשיאות"]) ∧
    (getsOffice true f = f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WisdomToOneSonOfficeToTheOther
