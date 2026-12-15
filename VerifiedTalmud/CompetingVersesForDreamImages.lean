import VerifiedTalmud.Catalog
/-! 56b:11–12. Measure the order prescribed for Isaiah and Hosea in discrete time, without claims about dream outcomes. Let the two deadlines be the rival verses in Isaiah and Jeremiah respectively. -/
namespace Talmud.CompetingVersesForDreamImages
open Catalog

def paragraph11 : List String := ["הרואה", "שופר", "בחלום", "ישכים", "ויאמר", "(ישעיהו", "כז,", "יג)", "והיה", "ביום", "ההוא", "יתקע", "בשופר", "גדול", "קודם", "שיקדמנו", "פסוק", "אחר", "(הושע", "ה,", "ח)", "תקעו", "שופר", "בגבעה"]
def paragraph12 : List String := ["הרואה", "כלב", "בחלום", "ישכים", "ויאמר", "(שמות", "יא,", "ז)", "ולכל", "בני", "ישראל", "לא", "יחרץ", "כלב", "לשונו", "קודם", "שיקדמנו", "פסוק", "אחר", "(ישעיהו", "נו,", "יא)", "והכלבים", "עזי", "נפש", "הרואה", "ארי", "בחלום", "ישכים", "ויאמר", "(עמוס", "ג,", "ח)", "אריה", "שאג", "מי", "לא", "יירא", "קודם", "שיקדמנו", "פסוק", "אחר", "(ירמיהו", "ד,", "ז)", "עלה", "אריה", "מסבכו"]

def words : List String := paragraph11 ++ paragraph12
abbrev precedes (chosen rival : Nat) := chosen < rival

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 5).take 1 = ["(ישעיהו"]) else
  if p = «hoshea-(the-prophet)» then decide ((words.drop 18).take 1 = ["(הושע"]) else
  if p = «amos» then decide ((words.drop 54).take 1 = ["(עמוס"]) else
  if p = «jeremiah» then decide ((words.drop 66).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (n d r : Nat) :
    (inPassage «isaiah» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «amos» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 0).take 5 = ["הרואה", "שופר", "בחלום", "ישכים", "ויאמר"] ∧
     (words.drop 11).take 7 = ["יתקע", "בשופר", "גדול", "קודם", "שיקדמנו", "פסוק", "אחר"] ∧
     (words.drop 21).take 3 = ["תקעו", "שופר", "בגבעה"]) ∧
    (precedes (n+d) r ↔ n < r ∧ d < r-n) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

theorem consequence (t d l : Nat) :
    (inPassage «isaiah» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «amos» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 35).take 4 = ["לא", "יחרץ", "כלב", "לשונו"] ∧
     (words.drop 46).take 3 = ["והכלבים", "עזי", "נפש"] ∧
     (words.drop 57).take 5 = ["אריה", "שאג", "מי", "לא", "יירא"] ∧
     (words.drop 69).take 3 = ["עלה", "אריה", "מסבכו"]) ∧
    (precedes t d ∧ precedes t l ↔ t < min d l) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

end Talmud.CompetingVersesForDreamImages
