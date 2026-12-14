import VerifiedTalmud.Catalog
/-! 82b:11. Count the six offerings listed in the verse that Shmuel cites in the name of Rabbi Eliezer. Pair each of the six offerings with each of the five others. The passage uses only some of these comparisons. -/
namespace Talmud.SixOfferingsCompared
open Catalog

def words : List String := ["ורבי", "עקיבא", "פסח", "דאינו", "בא", "אלא", "מן", "החולין", "מנא", "ליה", "נפקא", "ליה", "מהא", "דאמר", "שמואל", "משום", "ר'", "אליעזר", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 7 = ["לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים"]) ∧
    (k = 6 → k - 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 8 = ["פסח", "דאינו", "בא", "אלא", "מן", "החולין", "מנא", "ליה"]) ∧
    (k = 6 → 5*k = 30) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixOfferingsCompared
