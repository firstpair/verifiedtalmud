import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:1. Horayot 3b:23 introduces Zeira’s analogy for Rabbi Elazar. Model two routes to learning of the reversal. Assume the public announcement reaches the individual. The Gemara says an inquiry would have been answered. Separate the availability of an answer from whether the person actually asked. -/
namespace Talmud.PublicityAndInquiryAfterRetraction
open Catalog

def words : List String := ["ולא", "מבעיא", "למ\"ד", "צבור", "מייתי", "דמפרסמא", "מלתא", "אלא", "אפילו", "למ\"ד", "ב\"ד", "מביאין", "דלא", "מפרסמא", "מלתא", "אי", "הוה", "שאיל", "הוו", "אמרין", "ליה"]

def context3bp23 : List String := ["א\"ר", "זירא", "משל", "דר\"א", "למה", "הדבר", "דומה", "לאדם", "שאכל", "ספק", "חלב", "ספק", "שומן", "ונודע", "לו", "שמביא", "אשם"]
abbrev learn1889 (publicized asks told : Bool) := publicized || (asks && told)
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context3bp23.drop 1).take 1 = ["זירא"]) else
  if p = «rabbi-elazar-horayot-retraction» then decide ((context3bp23.drop 3).take 1 = ["דר\"א"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-horayot-retraction» = true ∧
     (words.drop 3).take 4 = ["צבור", "מייתי", "דמפרסמא", "מלתא"] ∧
     (words.drop 10).take 5 = ["ב\"ד", "מביאין", "דלא", "מפרסמא", "מלתא"]) ∧
    (learn1889 true a t ≠ learn1889 false a t ↔ a = false ∨ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-horayot-retraction» = true ∧
     (words.drop 15).take 6 = ["אי", "הוה", "שאיל", "הוו", "אמרין", "ליה"]) ∧
    (learn1889 p false t ≠ learn1889 p true t ↔ p = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.PublicityAndInquiryAfterRetraction
