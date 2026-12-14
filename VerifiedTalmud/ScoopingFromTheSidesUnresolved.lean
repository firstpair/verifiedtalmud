import VerifiedTalmud.Catalog
/-! 47b:11–12. The dilemmas about taking the handful from below or from the sides end in teiku. The first flag marks the usual manner of filling the hands; the second that the case was raised as a dilemma. A raised case outside the usual manner stays unsettled. Rav Pappa takes it as obvious that the verse means the way people usually fill their hands, so that manner is settled whatever else is asked; his own dilemmas concern other manners. -/
namespace Talmud.ScoopingFromTheSidesUnresolved
open Catalog

def paragraph11 : List String := ["מלמטה", "למעלה", "מהו", "מן", "הצדדין", "מהו", "תיקו"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "מלא", "חפניו", "כדחפני", "אינשי", "בעי", "רב", "פפא", "חפן", "בראשי", "אצבעותיו", "מהו", "מלמטה", "למעלה", "מהו", "מן", "הצד", "מהו", "חפן", "בזו", "ובזו", "וקרבן", "זו", "אצל", "זו", "מהו", "תיקו"]

def words : List String := paragraph11 ++ paragraph12
abbrev settled (usualManner asked : Bool) := usualManner || !asked

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["מן", "הצדדין", "מהו", "תיקו"]) ∧
    (settled u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 9 = ["אמר", "רב", "פפא", "פשיטא", "לי", "מלא", "חפניו", "כדחפני", "אינשי"]) ∧
    (settled true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ScoopingFromTheSidesUnresolved
