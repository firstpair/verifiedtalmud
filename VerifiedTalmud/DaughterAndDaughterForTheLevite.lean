import VerifiedTalmud.Catalog
/-! 68b:5–6. The flags mark expounding the prefix vav and a whole superfluous verse. “Daughter” and “and daughter” include them. Same flags. Rabbi Akiva expounds the vav; even the Rabbis agree, since the whole verse is superfluous. -/
namespace Talmud.DaughterAndDaughterForTheLevite
open Catalog

def paragraph5 : List String := ["אשכחן", "כהנת", "לויה", "וישראלית", "מנלן", "כדא\"ר", "אבא", "אמר", "רב", "בת", "ובת", "הכא", "נמי", "בת", "ובת"]
def paragraph6 : List String := ["כמאן", "כר\"ע", "דדריש", "ווין", "אפילו", "תימא", "רבנן", "כוליה", "ובת", "קרא", "יתירא", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev included (expoundsVav extraVerse : Bool) : Bool := expoundsVav || extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 6).take 1 = ["אבא"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["בת", "ובת", "הכא", "נמי", "בת", "ובת"]) ∧
    (included true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 2 = ["דדריש", "ווין"]) ∧
    (included false true = true ∧ included false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DaughterAndDaughterForTheLevite
