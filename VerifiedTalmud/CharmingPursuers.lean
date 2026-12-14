import VerifiedTalmud.Catalog
/-! 3b:29. A true flag means the creatures are pursuing the person. The baraita treats large and small alike. -/
namespace Talmud.CharmingPursuers
open Catalog

def words : List String := ["א\"ל", "כדתניא", "וחובר", "חבר", "אחד", "חובר", "גדול", "ואחד", "חובר", "קטן", "ואפי'", "חובר", "לנחשים", "ועקרבים", "חייב", "אמר", "אביי", "האי", "מאן", "דבעי", "למיצמד", "זיבורא", "ועקרבא", "אסור", "ואי", "קאתו", "בתריה", "שרי"]

abbrev allowed (pursued : Bool) := pursued
abbrev liableCharmer (_large : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["ואי", "קאתו", "בתריה", "שרי"]) ∧
    (allowed p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["אחד", "חובר", "גדול", "ואחד", "חובר", "קטן"]) ∧
    (liableCharmer a = liableCharmer b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CharmingPursuers
