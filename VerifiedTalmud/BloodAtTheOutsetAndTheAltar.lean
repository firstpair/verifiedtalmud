import VerifiedTalmud.Catalog
/-! 40b:1–4. Rav Pappa lists the terms and Rav Aḥa bar Yaakov explains the finger inclusion. Hold the stated finger mark harmless. Enough blood from the outset and actual immersion rather than wiping are independent requirements. Add the previously inaugurated incense altar as a separate condition on the sprinkling. A valid dip by itself cannot remove this condition. -/
namespace Talmud.BloodAtTheOutsetAndTheAltar
open Catalog

def paragraph1 : List String := ["אמין", "שבאצבע", "בדם", "שיהא", "בדם", "שיעור", "טבילה", "מעיקרא", "וטבל", "ולא", "מספג"]
def paragraph2 : List String := ["ואיצטריך", "למכתב", "בדם", "דאי", "כתב", "רחמנא", "וטבל", "הוה", "אמינא", "אע\"ג", "דליכא", "שיעור", "טבילה", "מעיקרא", "כתב", "רחמנא", "בדם"]
def paragraph3 : List String := ["ואי", "כתב", "רחמנא", "בדם", "ה\"א", "אפי'", "מספג", "כתב", "רחמנא", "וטבל"]
def paragraph4 : List String := ["מזבח", "קטרת", "סמים", "למה", "לי", "שאם", "לא", "נתחנך", "המזבח", "בקטורת", "הסמים", "לא", "היה", "מזה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def context40ap15 : List String := ["אמר", "רב", "פפא", "לא", "נצרכא", "אלא", "לאת", "דם", "ובטבילה", "את", "אמר", "רב", "אחא", "בר", "יעקב", "לא", "נצרכא", "להכשיר"]
def validDip (initial dipping _fingerMark : Bool) := initial && dipping
def service (dip inaugurated : Bool) := dip && inaugurated
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context40ap15.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-aha-b-yaakov» then decide ((context40ap15.drop 11).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (i d m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 2 = ["אמין", "שבאצבע"] ∧
     (words.drop 3).take 5 = ["שיהא", "בדם", "שיעור", "טבילה", "מעיקרא"] ∧
     (words.drop 11).take 3 = ["ואיצטריך", "למכתב", "בדם"] ∧
     (words.drop 32).take 3 = ["ה\"א", "אפי'", "מספג"]) ∧
    (validDip i d m = true ↔ i = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 38).take 3 = ["מזבח", "קטרת", "סמים"] ∧
     (words.drop 43).take 9 = ["שאם", "לא", "נתחנך", "המזבח", "בקטורת", "הסמים", "לא", "היה", "מזה"]) ∧
    (service d true ≠ service d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BloodAtTheOutsetAndTheAltar
