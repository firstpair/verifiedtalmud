import VerifiedTalmud.Catalog
/-! 21b:4–5. The first flag says the object protects what lies under it, the second that it is a bed. If protecting what is beneath made oxen a tent, a bed that shelters shoes beneath it would be one too. The first flag says the body is made to protect its own innards, as the verse in Job describes; the second says the object is a bed. An ox’s body is such a covering; a bed is not. -/
namespace Talmud.OxenThatShelterTheirInnards
open Catalog

def paragraph4 : List String := ["כי", "אתא", "רבין", "א\"ר", "אלעזר", "שאני", "שוורים", "הואיל", "ומגינים", "על", "הרועים", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "אי", "הכי", "מטה", "נמי", "הואיל", "ומגינה", "על", "מנעלים", "וסנדלים", "שתחתיה"]
def paragraph5 : List String := ["אלא", "אמר", "רבא", "שאני", "שוורים", "הואיל", "ועשוים", "להגין", "על", "בני", "מעים", "שלהן", "שנאמר", "(איוב", "י,", "יא)", "עור", "ובשר", "תלבישני", "ובעצמות", "וגידים", "תסוככני"]

def words : List String := paragraph4 ++ paragraph5
abbrev objectionHolds (protectsBelow isBed : Bool) := protectsBelow && isBed
abbrev oxIsTent (protectsOwnInnards isBed : Bool) := protectsOwnInnards && !isBed

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 0).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 3 = ["אלעזר", "שאני", "שוורים"]) else
  if p = «rava» then decide ((words.drop 27).take 4 = ["אלא", "אמר", "רבא", "שאני"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["הואיל", "ומגינה", "על", "מנעלים", "וסנדלים", "שתחתיה"]) ∧
    (objectionHolds true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["הואיל", "ועשוים", "להגין", "על", "בני", "מעים", "שלהן"]) ∧
    (oxIsTent p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OxenThatShelterTheirInnards
