import VerifiedTalmud.Catalog
/-! 41a:2–5. The flags mark Rabbi Akiva’s view and a place designated by the owner. Rabbi Yishmael needs no knowledge of the owner even where no place was designated; Rabbi Akiva needs it. The flags mark moving it for his own use and its breaking in his hand. Moved for his own use he is liable whether it broke in his hand or after he set it down; moved for the barrel’s sake he is exempt. -/
namespace Talmud.BarrelMovedWithoutTheOwner
open Catalog

def paragraph2 : List String := ["אי", "רבי", "ישמעאל", "מאי", "איריא", "לא", "יחדו", "אפילו", "יחדו", "נמי"]
def paragraph3 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "יחדו", "דמקומה", "הוא", "אלא", "אפילו", "לא", "יחדו", "דלאו", "מקומה", "הוא", "לא", "בעינן", "דעת", "בעלים"]
def paragraph4 : List String := ["אימא", "סיפא", "יחדו", "לה", "הבעלים", "מקום", "וטלטלה", "ונשברה", "בין", "מתוך", "ידו", "בין", "משהניחה", "לצרכו", "חייב", "לצרכה", "פטור", "אתאן", "לר\"ע", "דאמר", "בעינן", "דעת", "בעלים"]
def paragraph5 : List String := ["אי", "ר\"ע", "מאי", "איריא", "יחדו", "אפילו", "לא", "יחדו", "נמי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev needsOwner (akivaView designated : Bool) : Bool := akivaView
abbrev liable (forOwnUse brokeInHand : Bool) : Bool := forOwnUse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 53).take 2 = ["ר\"ע", "מאי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 4 = ["לא", "בעינן", "דעת", "בעלים"]) ∧
    (needsOwner false d = false ∧ needsOwner true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 7 = ["בין", "מתוך", "ידו", "בין", "משהניחה", "לצרכו", "חייב"]) ∧
    (liable true b = true ∧ liable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BarrelMovedWithoutTheOwner
