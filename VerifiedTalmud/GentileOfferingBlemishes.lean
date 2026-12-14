import VerifiedTalmud.Catalog
/-! 7a:4–5. The flags record a missing limb, another blemish, and the force of the verse applied to offerings from gentiles. Without the verse, only the Noahide restriction on missing limbs would apply. The verse removes that supposition. -/
namespace Talmud.GentileOfferingBlemishes
open Catalog

def paragraph4 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "נמי", "אורחיה", "דקרא", "הוא", "אין", "ה\"נ", "אלא", "קבלת", "הדם", "מנא", "ליה", "נפקא", "ליה", "מהא", "(ויקרא", "כב,", "כה)", "ומיד", "בן", "נכר", "לא", "תקריבו", "זו", "היא", "קבלת", "הדם", "שאמר", "רבי", "יוסי", "ברבי", "יהודה"]
def paragraph5 : List String := ["ולתנא", "קמא", "האי", "לא", "תקריבו", "למה", "לי", "מיבעי", "ליה", "להאי", "ס\"ד", "אמינא", "הואיל", "ולא", "נצטוו", "בני", "נח", "אלא", "על", "מחוסר", "אברים", "לא", "שנא", "במזבח", "דידהו", "ולא", "שנא", "במזבח", "דידן", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev accepted (missingLimb otherBlemish verse : Bool) := !missingLimb && !(otherBlemish && verse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 32).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (b v : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 21).take 5 = ["ומיד", "בן", "נכר", "לא", "תקריבו"]) ∧
    (accepted true b v = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 47).take 9 = ["הואיל", "ולא", "נצטוו", "בני", "נח", "אלא", "על", "מחוסר", "אברים"]) ∧
    (accepted false true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GentileOfferingBlemishes
