import VerifiedTalmud.Catalog
/-! 27b:5. Rabbi counts two occurrences of the word in the passage and gives each a separate referent. Count one occurrence for the husband and one for the paramour. -/
namespace Talmud.TwoDefilementMentions
open Catalog

def words : List String := ["א\"ר", "יהושע", "כך", "היה", "דורש", "זכריה", "בן", "הקצב", "רבי", "אומר", "שני", "פעמים", "האמורים", "בפרשה", "נטמאה", "ונטמאה", "אחד", "לבעל", "ואחד", "לבועל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  if p = «rabbi-zechariah-b-hakatzav» then decide ((words.drop 5).take 3 = ["זכריה", "בן", "הקצב"]) else
  if p = «rabi» then decide ((words.drop 8).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (h p : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 6 = ["שני", "פעמים", "האמורים", "בפרשה", "נטמאה", "ונטמאה"]) ∧
    (h + p = 2 → h = 1 → p = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h p : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 4 = ["אחד", "לבעל", "ואחד", "לבועל"]) ∧
    (h = 1 → p = 1 → h + p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoDefilementMentions
