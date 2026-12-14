import VerifiedTalmud.Catalog
/-! 42b:1–2. The first flag marks that the measure ended inside the city, the second walking past the limit. He may carry in the whole city provided he does not cross the limit on foot. The flags mark pulling an object toward the permitted side and throwing it. The Gemara suggested throwing; Rav Huna answers that the mishna means pulling. -/
namespace Talmud.CarryingByPullingInTheCity
open Catalog

def paragraph1 : List String := ["היה", "מודד", "ובא", "וכלתה", "מדתו", "בחצי", "העיר", "מותר", "לטלטל", "בכל", "העיר", "כולה", "ובלבד", "שלא", "יעבור", "את", "התחום", "ברגליו", "במאי", "מטלטל", "לאו", "על", "ידי", "זריקה"]
def paragraph2 : List String := ["אמר", "רב", "הונא", "לא", "על", "ידי", "משיכה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCarryInCity (measureEndsInCity walksBeyond : Bool) := measureEndsInCity && !walksBeyond
abbrev permittedMethod (pulling throwing : Bool) := pulling && !throwing

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 11 = ["מותר", "לטלטל", "בכל", "העיר", "כולה", "ובלבד", "שלא", "יעבור", "את", "התחום", "ברגליו"]) ∧
    (mayCarryInCity true false = true ∧ mayCarryInCity true true = false ∧ mayCarryInCity false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 27).take 4 = ["לא", "על", "ידי", "משיכה"]) ∧
    (permittedMethod true false = true ∧ permittedMethod false t = false ∧ permittedMethod p true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.CarryingByPullingInTheCity
