import VerifiedTalmud.Catalog
/-! 32b:16–19. The first flag marks a dump where people are commonly found, the second one where nobody ever comes. The first makes the killing intentional, the second an accident; neither leads to exile. A dump used at night and not by day: by day it is not crowded, yet someone may happen to sit there, so the killer is exiled. -/
namespace Talmud.DemolishingAWallBesideAGarbageDump
open Catalog

def paragraph16 : List String := ["איבעי", "ליה", "עיוני", "בסותר", "בלילה"]
def paragraph17 : List String := ["בלילה", "נמי", "איבעי", "ליה", "עיוני", "בסותר", "את", "כותלו", "ביום", "לאשפה"]
def paragraph18 : List String := ["האי", "אשפה", "ה\"ד", "אי", "דשכיחי", "רבים", "מזיד", "הוא", "ואי", "לא", "שכיחי", "רבים", "אנוס", "הוא"]
def paragraph19 : List String := ["אמר", "רב", "פפא", "[לא", "צריכא", "אלא]", "באשפה", "העשויה", "להפנות", "בלילה", "ואינה", "עשויה", "להפנות", "ביום", "ואיכא", "דמיקרי", "ויתיב", "מזיד", "לא", "הוי", "דהא", "אינה", "עשויה", "להפנות", "ביום", "אנוס", "נמי", "לא", "הוי", "דהא", "איכא", "דמיקרי", "ויתיב"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev exiled (crowded nobodyEver : Bool) : Bool := !crowded && !nobodyEver

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (n c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 11 = ["אי", "דשכיחי", "רבים", "מזיד", "הוא", "ואי", "לא", "שכיחי", "רבים", "אנוס", "הוא"]) ∧
    (exiled true n = false ∧ exiled c true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 35).take 8 = ["באשפה", "העשויה", "להפנות", "בלילה", "ואינה", "עשויה", "להפנות", "ביום"]) ∧
    (exiled false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemolishingAWallBesideAGarbageDump
