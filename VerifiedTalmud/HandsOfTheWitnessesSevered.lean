import VerifiedTalmud.Catalog
/-! 45b:7–8. The first flag says the hands were severed after the testimony; the second that the witnesses lacked hands from the start. Shmuel exempts him when the hands the verse requires are missing. The verse requires the hand that already existed at the testimony, so witnesses handless from the start do not exempt him. -/
namespace Talmud.HandsOfTheWitnessesSevered
open Catalog

def paragraph7 : List String := ["אמר", "שמואל", "נקטעה", "יד", "העדים", "פטור", "מאי", "טעמא", "דבעינא", "(דברים", "יז,", "ז)", "יד", "העדים", "תהיה", "בו", "בראשונה", "וליכא"]
def paragraph8 : List String := ["אלא", "מעתה", "עדים", "גידמין", "דמעיקרא", "הכי", "נמי", "דפסילי", "שאני", "התם", "דאמר", "קרא", "יד", "העדים", "שהיתה", "כבר"]

def words : List String := paragraph7 ++ paragraph8
abbrev exempt (severedAfterTestimony handlessFromTheStart : Bool) : Bool := severedAfterTestimony && !handlessFromTheStart

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "נקטעה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["נקטעה", "יד", "העדים", "פטור"]) ∧
    (exempt s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 8 = ["שאני", "התם", "דאמר", "קרא", "יד", "העדים", "שהיתה", "כבר"]) ∧
    (exempt s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HandsOfTheWitnessesSevered
