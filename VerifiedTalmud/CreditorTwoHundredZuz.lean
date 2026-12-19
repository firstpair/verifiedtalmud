import VerifiedTalmud.Catalog
/-! 138b:1–2. Both. The flag says whether as debt. -/
namespace Talmud.CreditorTwoHundredZuz
open Catalog

def paragraph1 : List String := ["ידה", "על", "העליונה", "רצה", "נוטלתן", "רצה", "נוטלת", "כתובתה"]
def paragraph2 : List String := ["ושכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "בעל", "חובי", "כראוי", "לו", "נוטלן", "ונוטל", "את", "חובו", "ואם", "אמר", "בחובו", "נוטלן", "בחובו"]

def words : List String := paragraph1 ++ paragraph2
abbrev both5254 (asDebt : Bool) : Bool := !asDebt

theorem textualCase  :
    ((words.drop 19).take 4 = ["נוטלן", "ונוטל", "את", "חובו"]) ∧
    (both5254 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["ואם", "אמר", "בחובו", "נוטלן", "בחובו"]) ∧
    (both5254 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreditorTwoHundredZuz
