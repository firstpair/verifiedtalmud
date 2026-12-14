import VerifiedTalmud.Catalog
/-! 123b:5–7. All vessels except the large saw and the plow peg. Flags: like the plow peg; vessels in general permitted. Rav Naḥman’s gloss uses the abbreviation ר״נ and is not linked. The shoemaker’s knife, the butcher’s cleaver and the carpenter’s adze are like the plow peg and may not be moved. -/
namespace Talmud.ToolsLikeThePlowPeg
open Catalog

def paragraph5 : List String := ["מתני׳", "ר'", "יוסי", "אומר", "כל", "הכלים", "ניטלין", "חוץ", "מן", "המסר", "הגדול", "ויתד", "של", "מחרישה:"]
def paragraph6 : List String := ["גמ׳", "אמר", "ר\"נ", "האי", "אוכלא", "דקצרי", "כיתד", "של", "מחרישה", "דמיא"]
def paragraph7 : List String := ["אמר", "אביי", "חרבא", "דאושכפי", "וסכינא", "דאשכבתא", "וחצינא", "דנגרי", "כיתד", "של", "מחרישה", "דמי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev movable (likePlowPeg allVesselsPermitted : Bool) := allVesselsPermitted && !likePlowPeg

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «abaye» then decide ((words.drop 24).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 7 = ["כל", "הכלים", "ניטלין", "חוץ", "מן", "המסר", "הגדול"]) ∧
    (movable l true = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["אמר", "אביי", "חרבא", "דאושכפי"]) ∧
    (movable true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ToolsLikeThePlowPeg
