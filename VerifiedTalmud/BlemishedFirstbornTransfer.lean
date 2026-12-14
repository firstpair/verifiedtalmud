import VerifiedTalmud.Catalog
/-! 8b:7. A true flag means the recipient is an Israelite, a false flag another priest. The stated concern is that an Israelite might inflict a blemish and claim the priest gave it so. -/
namespace Talmud.BlemishedFirstbornTransfer
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "לא", "שנו", "אלא", "כהן", "לכהן", "אבל", "כהן", "לישראל", "אסור", "מ\"ט", "דלמא", "אזיל", "ישראל", "ושדי", "ביה", "מומא", "וממטי", "לחכם", "ואומר", "לו", "בכור", "זה", "נתן", "לי", "כהן", "במומו"]

abbrev allowed (toIsraelite : Bool) := !toIsraelite

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 9 = ["לא", "שנו", "אלא", "כהן", "לכהן", "אבל", "כהן", "לישראל", "אסור"]) ∧
    (allowed i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 23).take 6 = ["בכור", "זה", "נתן", "לי", "כהן", "במומו"]) ∧
    (allowed a = allowed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlemishedFirstbornTransfer
