import VerifiedTalmud.Catalog
/-! 49a:1–2. Both paid one priest and exactly one son died within the relevant period. Shmuel gives one father authority for the other. Only then does his standing survive either identification. Restrict the bar on writing for movables to a denial of receipt. With receipt admitted, uncertainty over the identity of the child need not defeat the joint claim. -/
namespace Talmud.TwoFathersAndOnePriest
open Catalog

def paragraph1 : List String := ["בבא", "בהרשאה"]
def paragraph2 : List String := ["והאמרי", "נהרדעי", "לא", "כתבינן", "אדרכתא", "אמטלטלי", "ה\"מ", "היכא", "דכפריה", "אבל", "היכא", "דלא", "כפריה", "כתבינן:"]

def words : List String := paragraph1 ++ paragraph2
def context48bp19 : List String := ["כהן", "אחד", "נמי", "ליזיל", "לגבי", "האי", "ולידחייה", "וליזיל", "לגבי", "האי", "ולידחייה", "אמר", "שמואל"]
def controlsClaim (authorized ownSonDied : Bool) := authorized || ownSonDied
def writeForMovables (denied : Bool) := !denied
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context48bp19.drop 11).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["בבא", "בהרשאה"]) ∧
    (((context48bp19.drop 0).take 7 = ["כהן", "אחד", "נמי", "ליזיל", "לגבי", "האי", "ולידחייה"]) ∧ ((controlsClaim a true && controlsClaim a false) = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 4 = ["לא", "כתבינן", "אדרכתא", "אמטלטלי"] ∧
     (words.drop 9).take 7 = ["היכא", "דכפריה", "אבל", "היכא", "דלא", "כפריה", "כתבינן:"]) ∧
    ((controlsClaim (writeForMovables d) true && controlsClaim (writeForMovables d) false) = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoFathersAndOnePriest
