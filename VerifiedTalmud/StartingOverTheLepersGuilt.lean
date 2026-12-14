import VerifiedTalmud.Catalog
/-! 61b:1–3. The first flag marks the view that an incomplete service starts over from the beginning (Rabbi Meir), the second that the verse “it” binds the rite to the animal already waved. Rabbi Elazar of the dispute is not named here: the text does not settle which Elazar. Rabbi Shimon is the Tanna. “And offer it” requires the same animal, so even on Rabbi Meir’s view there is no remedy; the Gemara leaves this as a difficulty for Rabbi Yoḥanan. -/
namespace Talmud.StartingOverTheLepersGuilt
open Catalog

def paragraph1 : List String := ["אשם", "מצורע", "ששחטו", "שלא", "לשמו", "באנו", "למחלוקת", "ר'", "מאיר", "ור'", "אלעזר", "ור'", "שמעון", "ר'", "מאיר", "דאמר", "יביא", "אחר", "ויתחיל", "בתחילה", "הכא", "נמי", "יביא", "אחר", "וישחוט"]
def paragraph2 : List String := ["ולר'", "אלעזר", "ור'", "שמעון", "שאומרים", "ממקום", "שפסק", "משם", "הוא", "מתחיל", "הכא", "אין", "לו", "תקנה"]
def paragraph3 : List String := ["מתקיף", "ליה", "רב", "חסדא", "והא", "(ויקרא", "יד,", "יב)", "אותו", "כתיב", "קשיא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev hasRemedy (startsOver sameAnimalWritten : Bool) := startsOver && !sameAnimalWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ר'", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["ור'", "שמעון"]) else
  if p = «rav-chisda» then decide ((words.drop 41).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["ר'", "מאיר", "דאמר", "יביא", "אחר", "ויתחיל", "בתחילה"]) ∧
    (hasRemedy true false = true ∧ hasRemedy false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 47).take 3 = ["אותו", "כתיב", "קשיא"]) ∧
    (hasRemedy s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StartingOverTheLepersGuilt
