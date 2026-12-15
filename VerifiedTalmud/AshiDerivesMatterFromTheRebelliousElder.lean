import VerifiedTalmud.Catalog
/-! 4a:11. The flags mark a ruling on part of a mitzva and on the whole of it. The court is liable only for part, not the whole. Same flags. The elder, too, is liable for part of a matter, not the whole; the verbal analogy makes the two rules coincide. -/
namespace Talmud.AshiDerivesMatterFromTheRebelliousElder
open Catalog

def words : List String := ["רב", "אשי", "אמר", "יליף", "דבר", "דבר", "מזקן", "ממרא", "דכתיב", "ביה", "בזקן", "ממרא", "(דברים", "יז,", "ח)", "כי", "יפלא", "ממך", "דבר", "לא", "תסור", "מן", "הדבר", "אשר", "יגידו", "לך", "ימין", "ושמאל", "מה", "ממרא", "מן", "הדבר", "ולא", "כל", "דבר", "אף", "בהוראה", "דבר", "ולא", "כל", "הגוף"]

abbrev courtLiable (part whole : Bool) : Bool := part && !whole
abbrev elderLiable (part whole : Bool) : Bool := part && !whole

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["יליף", "דבר", "דבר", "מזקן", "ממרא"]) ∧
    (courtLiable p w = true → w = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 7 = ["מה", "ממרא", "מן", "הדבר", "ולא", "כל", "דבר"]) ∧
    (elderLiable p w = courtLiable p w) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.AshiDerivesMatterFromTheRebelliousElder
