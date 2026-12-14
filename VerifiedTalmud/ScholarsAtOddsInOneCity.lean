import VerifiedTalmud.Catalog
/-! 32a:12–13. Count reading Scripture without melody and reciting Mishnah without song. The flag records that the two scholars of one city are not agreeable to each other in halakha. -/
namespace Talmud.ScholarsAtOddsInOneCity
open Catalog

def paragraph12 : List String := ["ואמר", "ר'", "שפטיה", "אמר", "ר'", "יוחנן", "כל", "הקורא", "בלא", "נעימה", "ושונה", "בלא", "זמרה", "עליו", "הכתוב", "אומר", "(יחזקאל", "כ,", "כה)", "וגם", "אני", "נתתי", "להם", "חוקים", "לא", "טובים", "וגו'"]
def paragraph13 : List String := ["מתקיף", "לה", "אביי", "משום", "דלא", "ידע", "לבסומי", "קלא", "(יחזקאל", "כ,", "כה)", "משפטים", "לא", "יחיו", "בהם", "קרית", "ביה", "אלא", "כדרב", "משרשיא", "דאמר", "שני", "תלמידי", "חכמים", "היושבים", "בעיר", "אחת", "ואין", "נוחין", "זה", "את", "זה", "בהלכה", "עליהם", "הכתוב", "אומר", "וגם", "אני", "נתתי", "להם", "חוקים", "לא", "טובים", "ומשפטים", "לא", "יחיו", "בהם"]

def words : List String := paragraph12 ++ paragraph13
abbrev verseApplies (atOdds : Bool) := atOdds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 46).take 1 = ["משרשיא"]) else
  false

theorem textualCase (r m : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 6).take 7 = ["כל", "הקורא", "בלא", "נעימה", "ושונה", "בלא", "זמרה"]) ∧
    (r = 1 → m = 1 → r + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 48).take 12 = ["שני", "תלמידי", "חכמים", "היושבים", "בעיר", "אחת", "ואין", "נוחין", "זה", "את", "זה", "בהלכה"]) ∧
    (verseApplies o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ScholarsAtOddsInOneCity
