import VerifiedTalmud.Catalog
/-! 28a:15–17. The offering is disqualified but there is no karet; the first flag marks intent outside its time, the second outside its place. “The soul that eats of it” refers to one case, outside its time, and excludes outside its place. -/
namespace Talmud.TwoVersesForPiggulAndKaret
open Catalog

def paragraph15 : List String := ["פסול", "ואין", "בו", "כרת", "כו':", "מנה\"מ", "אמר", "שמואל", "תרי", "קראי", "כתיבי"]
def paragraph16 : List String := ["מאי", "היא", "אמר", "רבה", "(ויקרא", "ז,", "יז)", "שלישי", "זהו", "חוץ", "לזמנו"]
def paragraph17 : List String := ["פיגול", "זהו", "חוץ", "למקומו", "והנפש", "האוכלת", "ממנו", "אחד", "ולא", "שנים", "זהו", "חוץ", "לזמנו", "ולמעוטי", "חוץ", "למקומו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev liableKaret (outsideTime outsidePlace : Bool) := outsideTime
abbrev disqualified (outsideTime outsidePlace : Bool) := outsideTime || outsidePlace

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["פסול", "ואין", "בו", "כרת"]) ∧
    (disqualified false true = true ∧ liableKaret false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 9 = ["אחד", "ולא", "שנים", "זהו", "חוץ", "לזמנו", "ולמעוטי", "חוץ", "למקומו"]) ∧
    (liableKaret true false = true ∧ disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesForPiggulAndKaret
