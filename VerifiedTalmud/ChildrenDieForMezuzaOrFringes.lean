import VerifiedTalmud.Catalog
/-! 32b:5. The first flag marks the mezuza verse, the second the promise of long days for the children that follows it. The tzitzit view rests on a verse cited by an amora written כהנא, or Shila Mari; Rabbi Meir, written ר"מ, and the speaker כהנא are not linked. One view names the sin of mezuza and the other the sin of fringes; the passage does not say which is whose. -/
namespace Talmud.ChildrenDieForMezuzaOrFringes
open Catalog

def words : List String := ["פליגי", "בה", "ר\"מ", "ור'", "יהודה", "חד", "אמר", "בעון", "מזוזה", "וחד", "אמר", "בעון", "ציצית", "בשלמא", "למ\"ד", "בעון", "מזוזה", "דכתיב", "(דברים", "יא,", "כ)", "וכתבתם", "על", "מזוזות", "ביתך", "וכתיב", "בתריה", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "אלא", "למ\"ד", "בעון", "ציצית", "מ\"ט", "א\"ר", "כהנא", "ואיתימא", "שילא", "מרי", "דכתיב", "(ירמיהו", "ב,", "לד)", "גם", "בכנפיך", "נמצאו", "דם", "נפשות", "אביונים", "נקיים", "ר\"נ", "בר", "יצחק", "אמר", "למ\"ד", "בעון", "מזוזה", "נמי", "מהכא", "דכתיב", "(ירמיהו", "ב,", "לד)", "לא", "במחתרת", "מצאתים", "שעשו", "פתחים", "כמחתרת"]

abbrev longLifeVerse (mezuzaVerse followedByPromise : Bool) := mezuzaVerse && followedByPromise
abbrev views (mezuza fringes : Nat) : Nat := mezuza + fringes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["ור'", "יהודה", "חד"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 11 = ["וכתבתם", "על", "מזוזות", "ביתך", "וכתיב", "בתריה", "למען", "ירבו", "ימיכם", "וימי", "בניכם"]) ∧
    (longLifeVerse true true = true ∧ longLifeVerse false f = false ∧ longLifeVerse m false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["חד", "אמר", "בעון", "מזוזה", "וחד", "אמר", "בעון", "ציצית"]) ∧
    (a = 1 → b = 1 → views a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold views
  omega

end Talmud.ChildrenDieForMezuzaOrFringes
