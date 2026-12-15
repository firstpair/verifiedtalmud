import VerifiedTalmud.Catalog
/-! 30a:3–4. The first flag marks a stolen offering, the second that everything already belongs to God, as the tax to the king in the parable. Even so, a stolen offering is not wanted. The first flag marks a dry lulav, the second a stolen one. A dry one lacks beauty; a stolen one is a mitzva that comes through a transgression; either makes it unfit. -/
namespace Talmud.StolenLulavAndTheKingsTax
open Catalog

def paragraph3 : List String := ["וא\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "מאי", "דכתיב", "(ישעיהו", "סא,", "ח)", "כי", "אני", "ה'", "אוהב", "משפט", "שונא", "גזל", "בעולה", "משל", "למלך", "בשר", "ודם", "שהיה", "עובר", "על", "בית", "המכס", "אמר", "לעבדיו", "תנו", "מכס", "למוכסים", "אמרו", "לו", "והלא", "כל", "המכס", "כולו", "שלך", "הוא", "אמר", "להם", "ממני", "ילמדו", "כל", "עוברי", "דרכים", "ולא", "יבריחו", "עצמן", "מן", "המכס", "אף", "הקב\"ה", "אמר", "אני", "ה'", "שונא", "גזל", "בעולה", "ממני", "ילמדו", "בני", "ויבריחו", "עצמן", "מן", "הגזל"]
def paragraph4 : List String := ["אתמר", "נמי", "אמר", "רבי", "אמי", "יבש", "פסול", "מפני", "שאין", "הדר", "גזול", "פסול", "משום", "דהוה", "ליה", "מצוה", "הבאה", "בעבירה"]

def words : List String := paragraph3 ++ paragraph4
abbrev offeringAccepted (stolen _kingsOwn : Bool) : Bool := !stolen
abbrev lulavFit (dry stolen : Bool) : Bool := !dry && !stolen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 71).take 3 = ["אמר", "רבי", "אמי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 17).take 3 = ["שונא", "גזל", "בעולה"]) ∧
    (offeringAccepted true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 79).take 8 = ["גזול", "פסול", "משום", "דהוה", "ליה", "מצוה", "הבאה", "בעבירה"]) ∧
    (lulavFit true s = false ∧ lulavFit d true = false ∧ lulavFit false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.StolenLulavAndTheKingsTax
