import VerifiedTalmud.Catalog
/-! 71a:8–9. The arguments are the capacity named, the capacity found, and whether a gift is read generously. Mar Zutra reads the words: he said a hundred, not a hundred and twenty. Rav Ashi infers from the mishna that a giver gives generously, so the recipient takes the house as found. -/
namespace Talmud.HouseOfAHundredBarrels
open Catalog

def paragraph8 : List String := ["ההוא", "דאמר", "להו", "הבו", "ליה", "לפלניא", "ביתא", "דמחזיק", "מאה", "גולפי", "אשתכח", "דהוה", "מחזיק", "מאה", "ועשרין", "אמר", "מר", "זוטרא", "מאה", "אמר", "ליה", "מאה", "ועשרין", "לא", "אמר", "ליה"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "מי", "לא", "תנן", "במה", "דברים", "אמורים", "במוכר", "אבל", "בנותן", "מתנה", "נותן", "את", "כולן", "אלמא", "מאן", "דיהיב", "מתנה", "בעין", "יפה", "יהיב", "ה\"נ", "מאן", "דיהיב", "מתנה", "בעין", "יפה", "יהיב:"]

def words : List String := paragraph8 ++ paragraph9
abbrev barrelsGiven (said found : Nat) (generous : Bool) : Nat := if generous then found else said

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 15).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 8 = ["מאה", "אמר", "ליה", "מאה", "ועשרין", "לא", "אמר", "ליה"]) ∧
    (barrelsGiven 100 120 false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 43).take 6 = ["מאן", "דיהיב", "מתנה", "בעין", "יפה", "יהיב"]) ∧
    (barrelsGiven 100 120 true = 120) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseOfAHundredBarrels
