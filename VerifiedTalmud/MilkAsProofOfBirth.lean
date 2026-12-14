import VerifiedTalmud.Catalog
/-! 20b:3–4. The second flag follows the majority of animals, as Rabbi Akiva does in the explanation of Rav Ḥanina of Sura. Split the animals that give milk into those that have given birth and those that have not; the first group is the majority. -/
namespace Talmud.MilkAsProofOfBirth
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "עקיבא", "אני", "לא", "באתי", "לידי", "מדה", "זו", "אלא", "כל", "שידוע", "כו':", "מאי", "איכא", "בין", "ר'", "עקיבא", "לר'", "יהושע"]
def paragraph4 : List String := ["אמר", "ר'", "חנינא", "מסורא", "חלב", "פוטר", "איכא", "בינייהו", "ר'", "עקיבא", "סבר", "חלב", "פוטר", "הלך", "אחר", "רוב", "בהמות", "ורוב", "בהמות", "אין", "חולבות", "אלא", "אם", "כן", "יולדות", "ור'", "יהושע", "סבר", "הא", "איכא", "מיעוטא", "דחולבות", "אע\"פ", "שאין", "יולדות"]

def words : List String := paragraph3 ++ paragraph4
abbrev exempt (gaveMilk followsMajority : Bool) := gaveMilk && followsMajority

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-from-sura» then decide ((words.drop 22).take 2 = ["חנינא", "מסורא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 2 = ["עקיבא", "סבר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 46).take 2 = ["יהושע", "סבר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-hanina-from-sura» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 8 = ["ורוב", "בהמות", "אין", "חולבות", "אלא", "אם", "כן", "יולדות"]) ∧
    (exempt true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b t : Nat) :
    (inPassage «rav-hanina-from-sura» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 48).take 4 = ["הא", "איכא", "מיעוטא", "דחולבות"]) ∧
    (a + b = t → b < a → 2 * b < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MilkAsProofOfBirth
