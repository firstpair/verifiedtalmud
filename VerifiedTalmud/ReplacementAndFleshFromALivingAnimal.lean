import VerifiedTalmud.Catalog
/-! 128b:11. Read the shorter attribution in light of the comparison below and the parallel naming Rabbi Yosei HaGelili. For the dimension compared with death, tissue classed here as replaceable fails the test. For the kidney and upper lip, use the passage’s assumptions of no replacement and no bones. Regardless of sinews, the replacement criterion then includes what Rabbi Akiva’s structural test excludes. -/
namespace Talmud.ReplacementAndFleshFromALivingAnimal
open Catalog

def words : List String := ["אי", "הכי", "אפילו", "בשר", "נמי", "לא", "ס\"ד", "דתניא", "יכול", "יהא", "בשר", "הפורש", "מן", "החי", "טמא", "ת\"ל", "וכי", "ימות", "מן", "הבהמה", "מה", "מיתה", "שאינה", "עושה", "חליפין", "אף", "כל", "שאינו", "עושה", "חליפין", "דברי", "ר'", "יוסי"]
def context128bp14 : List String := ["בין", "ר\"ע", "לר'", "יוסי", "הגלילי", "מאי", "איכא", "בינייהו", "אמר", "רב", "פפא", "כוליא", "וניב", "שפתים", "איכא", "בינייהו"]
def context128bp12 : List String := ["ר'", "עקיבא", "אומר", "בהמה", "מה", "בהמה", "גידים", "ועצמות", "אף", "כל", "גידים", "ועצמות", "רבי", "אומר", "בהמה", "מה", "בהמה", "בשר", "גידים", "ועצמות", "אף", "כל", "בשר", "גידים", "ועצמות"]
def context128bp15 : List String := ["תניא", "נמי", "גבי", "שרצים", "כהאי", "גוונא", "יכול", "בשר", "הפורש", "מן", "השרצים", "יהא", "טמא", "ת\"ל", "(ויקרא", "יא,", "לב)", "במותם", "מה", "מיתה", "שאינה", "עושה", "חליפין", "אף", "כל", "שאינה", "עושה", "חליפין", "דברי", "רבי", "יוסי", "הגלילי"]


def deathLike (regrows : Bool) := !regrows
def animalLike (sinews bones : Bool) := sinews && bones

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((context128bp14.drop 2).take 3 = ["לר'", "יוסי", "הגלילי"]) else
  if p = «rav-pappa» then decide ((context128bp14.drop 8).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-akiva» then decide ((context128bp12.drop 1).take 3 = ["עקיבא", "אומר", "בהמה"]) else
  false

theorem flesh (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (context128bp15.drop 28).take 4 = ["דברי", "רבי", "יוסי", "הגלילי"] ∧
     (words.drop 8).take 7 = ["יכול", "יהא", "בשר", "הפורש", "מן", "החי", "טמא"] ∧
     (words.drop 20).take 5 = ["מה", "מיתה", "שאינה", "עושה", "חליפין"] ∧
     (words.drop 30).take 3 = ["דברי", "ר'", "יוסי"]) ∧
    (deathLike true = false ∧ (deathLike r ≠ deathLike true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem kidney (r s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     (context128bp14.drop 11).take 5 = ["כוליא", "וניב", "שפתים", "איכא", "בינייהו"] ∧
     (words.drop 25).take 5 = ["אף", "כל", "שאינו", "עושה", "חליפין"]) ∧
    ((deathLike r = true ∧ animalLike s false = false) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.ReplacementAndFleshFromALivingAnimal
