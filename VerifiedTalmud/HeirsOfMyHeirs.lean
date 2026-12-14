import VerifiedTalmud.Catalog
/-! 125b:2–4. The first flag marks an heir of an heir and the second Rav Anan’s view. Rav Huna includes heirs of heirs. The first flag marks property that was only due to come to her. The Gemara infers that Rav Huna lets the husband take it like property she held. -/
namespace Talmud.HeirsOfMyHeirs
open Catalog

def paragraph2 : List String := ["אמר", "רב", "הונא", "לירתי", "ואפי'", "לירתי", "ירתי", "ורב", "ענן", "אמר", "לירתי", "ולא", "לירתי", "ירתי"]
def paragraph3 : List String := ["שלחו", "מתם", "הלכתא", "כוותיה", "דרב", "ענן", "ולאו", "מטעמיה", "הלכת'", "כוותיה", "דרב", "ענן", "דבעל", "לא", "ירית", "ולאו", "מטעמיה", "דאילו", "רב", "ענן", "סבר", "אע\"ג", "דהוה", "לי'", "ברא", "לברתיה", "לא", "ירית", "ולא", "היא", "דאילו", "הוה", "ליה", "ברא", "לברתיה", "ודאי", "ירית", "ובעל", "היינו", "טעמא", "דלא", "ירית", "משום", "דהוה", "ליה", "ראוי", "ואין", "הבעל", "נוטל", "בראוי", "כבמוחזק"]
def paragraph4 : List String := ["מכלל", "דרב", "הונא", "סבר", "בעל", "נוטל", "בראוי", "כבמוחזק"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev included (heirOfHeir ananView : Bool) := !(heirOfHeir && ananView)
abbrev husbandTakes (prospective hunaView : Bool) := !prospective || hunaView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-anan» then decide ((words.drop 8).take 1 = ["ענן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 10).take 4 = ["לירתי", "ולא", "לירתי", "ירתי"]) ∧
    (included h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 69).take 4 = ["בעל", "נוטל", "בראוי", "כבמוחזק"]) ∧
    (husbandTakes true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HeirsOfMyHeirs
