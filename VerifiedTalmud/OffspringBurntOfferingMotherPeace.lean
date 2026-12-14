import VerifiedTalmud.Catalog
/-! 25a:12–13. The offspring’s designation precedes the mother’s and stands. Only if he intended both from the start; Rabbi Meir does not allow it. -/
namespace Talmud.OffspringBurntOfferingMotherPeace
open Catalog

def paragraph12 : List String := ["מתני׳", "האומר", "ולדה", "של", "זו", "עולה", "והיא", "שלמים", "דבריו", "קיימים", "היא", "שלמים", "וולדה", "עולה", "הרי", "זה", "ולד", "זבחי", "שלמים", "דברי", "ר\"מ"]
def paragraph13 : List String := ["א\"ר", "יוסי", "אם", "לכן", "נתכוין", "תחלה", "הואיל", "ואי", "אפשר", "לקרות", "שני", "שמות", "כאחת", "דבריו", "קיימין", "ואם", "משאמר", "הרי", "זו", "שלמים", "נמלך", "ואמר", "ולדה", "עולה", "הרי", "זו", "ולדה", "שלמים"]

def words : List String := paragraph12 ++ paragraph13
abbrev offspringBurnt (offspringNamedFirst intendedFromStart yoseView : Bool) := offspringNamedFirst || (yoseView && intendedFromStart)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (i y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 9 = ["האומר", "ולדה", "של", "זו", "עולה", "והיא", "שלמים", "דבריו", "קיימים"]) ∧
    (offspringBurnt true i y = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases y <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 4 = ["אם", "לכן", "נתכוין", "תחלה"]) ∧
    (offspringBurnt false i true = i ∧ offspringBurnt false i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OffspringBurntOfferingMotherPeace
