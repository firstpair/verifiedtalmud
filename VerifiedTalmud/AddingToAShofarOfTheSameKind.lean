import VerifiedTalmud.Catalog
/-! 27b:7. The first flag is Rabbi Natan’s view, the second that the addition is of the same substance. For the first tanna any addition disqualifies. A patch of the same substance leaves it fit; a foreign one disqualifies. Rabbi Natan is taken to be the Tanna Rabbi Natan the Babylonian. -/
namespace Talmud.AddingToAShofarOfTheSameKind
open Catalog

def words : List String := ["דיבק", "שברי", "שופרות", "פסול:", "ת\"ר", "הוסיף", "עליו", "כל", "שהוא", "בין", "במינו", "בין", "שלא", "במינו", "פסול", "ניקב", "וסתמו", "בין", "במינו", "בין", "שלא", "במינו", "פסול", "ר'", "נתן", "אומר", "במינו", "כשר", "שלא", "במינו", "פסול"]

abbrev fitAfterAddition (natanView sameKind : Bool) : Bool := natanView && sameKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 24).take 1 = ["נתן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 5).take 10 = ["הוסיף", "עליו", "כל", "שהוא", "בין", "במינו", "בין", "שלא", "במינו", "פסול"]) ∧
    (fitAfterAddition false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 24).take 4 = ["נתן", "אומר", "במינו", "כשר"]) ∧
    (fitAfterAddition true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.AddingToAShofarOfTheSameKind
