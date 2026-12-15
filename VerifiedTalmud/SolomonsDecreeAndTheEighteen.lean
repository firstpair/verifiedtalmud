import VerifiedTalmud.Catalog
/-! 15a:1–2. Solomon decreed impurity of hands for sacred items; the later sages (Shammai, Hillel and their disciples in the English; “they” in the Hebrew, left unnamed) extended it to teruma. Flags: sacred food, teruma, and the later decree. Rav Yehuda says in Shmuel’s name that the same eighteen matters were disputed and then decreed; the baraita objects that they were disputed one day and agreed the next. The model compares the two counts in Shmuel’s statement. -/
namespace Talmud.SolomonsDecreeAndTheEighteen
open Catalog

def paragraph1 : List String := ["שלמה", "גזר", "לקדשים", "ואתו", "אינהו", "וגזור", "אף", "לתרומה"]
def paragraph2 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "שמואל", "י\"ח", "גזרו", "ובי\"ח", "נחלקו", "והתניא", "הושוו", "בו", "ביום", "נחלקו", "ולמחר", "הושוו"]

def words : List String := paragraph1 ++ paragraph2
abbrev handsImpureFor (sacred teruma later : Bool) : Bool := sacred || (teruma && later)
abbrev settledSameDay (decreed disputed : Nat) : Bool := decide (decreed = disputed)

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 0).take 2 = ["שלמה", "גזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 8 = ["שלמה", "גזר", "לקדשים", "ואתו", "אינהו", "וגזור", "אף", "לתרומה"]) ∧
    (handsImpureFor false true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 6 = ["הושוו", "בו", "ביום", "נחלקו", "ולמחר", "הושוו"]) ∧
    (settledSameDay 18 18 = true ∧ settledSameDay 18 17 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SolomonsDecreeAndTheEighteen
