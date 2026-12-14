import VerifiedTalmud.Catalog
/-! 63b:10–11. Each decree answers one sin: slaughter was banned for neglect of the priestly gifts, the bathhouses for neglect of immersion, and exhuming the dead (counted as the fixed third term) for rejoicing on the gentiles’ festivals. Rabba bar Shmuel reads “the hand of the Lord against your fathers” as the exhuming of the dead; that decree is the constant term, owed to rejoicing on gentile festivals, and remains even when gifts and immersion are kept. -/
namespace Talmud.ThreeDecreesOfTheHabbarim
open Catalog

def paragraph10 : List String := ["גזרו", "על", "ג'", "מפני", "ג'", "גזרו", "על", "הבשר", "מפני", "המתנות", "גזרו", "על", "המרחצאות", "מפני", "הטבילה"]
def paragraph11 : List String := ["קא", "מחטטי", "שכבי", "מפני", "ששמחים", "ביום", "אידם", "שנאמר", "(שמואל", "א", "יב,", "טו)", "והיתה", "יד", "ה'", "בכם", "ובאבותיכם", "אמר", "רבה", "בר", "שמואל", "זו", "חטוטי", "שכבי", "דאמר", "מר", "בעון", "חיים", "מתים", "מתחטטין"]

def words : List String := paragraph10 ++ paragraph11
abbrev decreed (neglectGifts neglectImmersion : Bool) : Nat := (if neglectGifts then 1 else 0) + (if neglectImmersion then 1 else 0) + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 32).take 4 = ["אמר", "רבה", "בר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 5).take 5 = ["גזרו", "על", "הבשר", "מפני", "המתנות"]) ∧
    (decreed true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 32).take 7 = ["אמר", "רבה", "בר", "שמואל", "זו", "חטוטי", "שכבי"]) ∧
    (decreed false false = 1 ∧ decreed true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDecreesOfTheHabbarim
