import VerifiedTalmud.Catalog
/-! 11a:20–21. Rabbi Yehuda: not even if it dies; the Rabbis: yes, provided no blemish is made. The flags mark Rabbi Yehuda’s view and making a blemish. A person anxious about his animal may come to make a blemish, so Rabbi Yehuda forbids even bloodletting. -/
namespace Talmud.BloodlettingTheFirstbornAnimal
open Catalog

def paragraph20 : List String := ["וכל", "היכא", "דבדיל", "מיניה", "לא", "גזר", "רבי", "יהוד'", "והתניא", "בכור", "שאחזו", "דם", "אפי'", "הוא", "מת", "אין", "מקיזין", "לו", "דם", "דברי", "ר'", "יהודה"]
def paragraph21 : List String := ["וחכ\"א", "יקיז", "ובלבד", "שלא", "יטיל", "בו", "מום", "התם", "מתוך", "שאדם", "בהול"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayLet (yehuda blemish : Bool) := !yehuda && !blemish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 7 = ["אין", "מקיזין", "לו", "דם", "דברי", "ר'", "יהודה"]) ∧
    (mayLet y b = true ↔ y = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 6 = ["יקיז", "ובלבד", "שלא", "יטיל", "בו", "מום"]) ∧
    (mayLet false false = true ∧ mayLet true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodlettingTheFirstbornAnimal
