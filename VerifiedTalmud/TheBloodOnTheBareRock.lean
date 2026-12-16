import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 57b:8. The first field identifies Zechariah son of Jehoiada in the preceding narrative, resumed here in the aligned English. The second identifies the biblical source, Ezekiel. The image joins a bare rock to blood remaining uncovered. The comparison is an interpretation of the verse. -/
namespace Talmud.TheBloodOnTheBareRock
open Catalog

def words : List String := ["היינו", "דכתיב", "(יחזקאל", "כד,", "ח)", "נתתי", "את", "דמה", "על", "צחיח", "סלע", "לבלתי", "הכסות"]

abbrev allusion613 := («zechariah-son-of-jehoiada»,«ezekiel»)
abbrev image613 (bare covered : Bool) := bare && !covered

def inPassage (p : Person) : Bool :=
  if p = «zechariah-son-of-jehoiada» then decide ((words.drop 0).take 2 = ["היינו", "דכתיב"]) else
  if p = «ezekiel» then decide ((words.drop 2).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «zechariah-son-of-jehoiada» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 5 = ["היינו", "דכתיב", "(יחזקאל", "כד,", "ח)"]) ∧
    (allusion613.1 = «zechariah-son-of-jehoiada» ∧ allusion613.2 = «ezekiel» ∧ allusion613.1 ≠ allusion613.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b c : Bool) :
    (inPassage «zechariah-son-of-jehoiada» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 5).take 8 = ["נתתי", "את", "דמה", "על", "צחיח", "סלע", "לבלתי", "הכסות"]) ∧
    (image613 b c = true ↔ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.TheBloodOnTheBareRock
