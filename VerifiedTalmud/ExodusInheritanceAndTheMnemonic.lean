import VerifiedTalmud.Catalog
/-! 117b:3–4. Track the direct address to the Exodus generation in the proposed proof. This does not determine the number of individual portions. Count after the mnemonic label. Keep Joseph and Manasseh as cues for tribal questions without assigning speakers. -/
namespace Talmud.ExodusInheritanceAndTheMnemonic
open Catalog

def paragraph3 : List String := ["מאי", "משמע", "דהאי", "(במדבר", "כו,", "נה)", "לשמות", "מטות", "אבותם", "ביוצאי", "מצרים", "כתיב", "דלמא", "לשבטים", "קאמר", "לה", "דכתיב", "(שמות", "ו,", "ח)", "ונתתי", "אותה", "לכם", "מורשה", "אני", "ה'", "ירושה", "היא", "לכם", "מאבותיכם", "וליוצאי", "מצרים", "קאמר", "להו:"]
def paragraph4 : List String := ["סימן", "לרב", "צלפחד", "ויוסף", "איכפל", "מנשה", "יחשב:"]

def words : List String := paragraph3 ++ paragraph4
abbrev cues := paragraph4.drop 1
abbrev addressed (exodus tribalOnly : Bool) := exodus && !tribalOnly

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 36).take 1 = ["צלפחד"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «zelophehad» = true ∧
     (words.drop 12).take 4 = ["דלמא", "לשבטים", "קאמר", "לה"] ∧
     (words.drop 26).take 8 = ["ירושה", "היא", "לכם", "מאבותיכם", "וליוצאי", "מצרים", "קאמר", "להו:"]) ∧
    (addressed true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «zelophehad» = true ∧
     (words.drop 34).take 7 = ["סימן", "לרב", "צלפחד", "ויוסף", "איכפל", "מנשה", "יחשב:"]) ∧
    (cues.length = 6 ∧ cues[1]? = some "צלפחד" ∧ cues[2]? = some "ויוסף" ∧ cues[4]? = some "מנשה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExodusInheritanceAndTheMnemonic
