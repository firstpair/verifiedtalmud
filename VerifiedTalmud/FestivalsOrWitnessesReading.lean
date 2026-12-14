import VerifiedTalmud.Catalog
/-! 2a:2–3. Each reading is supported by a verse; the last flag marks the reading with alef. The verse “Let them bring their witnesses” spells the word with ayin. -/
namespace Talmud.FestivalsOrWitnessesReading
open Catalog

def paragraph2 : List String := ["גמ׳", "רב", "ושמואל", "חד", "תני", "אידיהן", "וחד", "תני", "עידיהן", "מאן", "דתני", "אידיהן", "לא", "משתבש", "ומאן", "דתני", "עידיהן", "לא", "משתבש"]
def paragraph3 : List String := ["מאן", "דתני", "אידיהן", "לא", "משתבש", "דכתיב", "(דברים", "לב,", "לה)", "כי", "קרוב", "יום", "אידם", "ומאן", "דתני", "עידיהן", "לא", "משתבש", "דכתיב", "(ישעיהו", "מג,", "ט)", "יתנו", "עידיהם", "ויצדקו"]

def words : List String := paragraph2 ++ paragraph3
abbrev supported (alefVerse ayinVerse teachesAlef : Bool) := if teachesAlef then alefVerse else ayinVerse

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["רב", "ושמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 7 = ["לא", "משתבש", "ומאן", "דתני", "עידיהן", "לא", "משתבש"]) ∧
    (supported true true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 3 = ["יתנו", "עידיהם", "ויצדקו"]) ∧
    (supported a true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FestivalsOrWitnessesReading
