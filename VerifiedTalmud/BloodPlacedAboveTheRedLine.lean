import VerifiedTalmud.Catalog
/-! 27b:1–2. The flags mark blood placed above or below its line, blood placed on the wrong altar, and the tanna who says it is gathered back. Blood placed on the wrong side of the red line is not gathered on any view. -/
namespace Talmud.BloodPlacedAboveTheRedLine
open Catalog

def paragraph1 : List String := ["ומשנתינו", "כדברי", "האומר", "לא", "יאספנו"]
def paragraph2 : List String := ["ורב", "חסדא", "אמר", "אבימי", "הכל", "מודין", "בניתנין", "למטה", "שנתנן", "למעלה", "שלא", "יאספנו", "וכל", "שכן", "בניתנין", "למעלה", "שנתנן", "למטה", "הואיל", "ודמים", "העליונים", "למטה", "הן", "באין", "לא", "נחלקו", "אלא", "בניתנין", "לפנים", "שנתנן", "בחוץ", "בחוץ", "שנתנן", "לפנים", "שר'", "יוסי", "אומר", "יאספנו", "ור\"ש", "אומר", "לא", "יאספנו"]

def words : List String := paragraph1 ++ paragraph2
abbrev gathered (wrongHeight wrongAltar tannaSaysGather : Bool) : Bool := !wrongHeight && wrongAltar && tannaSaysGather

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 1 = ["חסדא"]) else
  if p = «avimi» then decide ((words.drop 8).take 1 = ["אבימי"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 0).take 5 = ["ומשנתינו", "כדברי", "האומר", "לא", "יאספנו"]) ∧
    (gathered h a false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 9).take 8 = ["הכל", "מודין", "בניתנין", "למטה", "שנתנן", "למעלה", "שלא", "יאספנו"]) ∧
    (gathered true a t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.BloodPlacedAboveTheRedLine
