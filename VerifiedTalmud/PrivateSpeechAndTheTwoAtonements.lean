import VerifiedTalmud.Catalog
/-! 88b:11–14. Use the private setting as the relevant similarity and retain the robe for public speech under the concluding distinction. For deliberate bloodshed distinguish knowledge of the actor and prior warning. None leaves the case outside the two proposed remedies. -/
namespace Talmud.PrivateSpeechAndTheTwoAtonements
open Catalog

def paragraph11 : List String := ["ותני", "דבי", "רבי", "ישמעאל", "על", "מה", "קטורת", "מכפרת", "על", "לשון", "הרע", "יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]
def paragraph12 : List String := ["קשיא", "לשון", "הרע", "אלשון", "הרע", "קשיא", "שפיכות", "דמים", "אשפיכות", "דמים"]
def paragraph13 : List String := ["לא", "קשיא", "הא", "דידיע", "מאן", "קטליה", "הא", "דלא", "ידיע", "מאן", "קטליה", "אי", "דידיע", "מאן", "קטליה", "בר", "קטלא", "הוא", "במזיד", "ולא", "אתרו", "ביה"]
def paragraph14 : List String := ["ולשון", "הרע", "אלשון", "הרע", "נמי", "לא", "קשיא", "הא", "בצינעא", "הא", "בפרהסיא:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev speechRemedy (privateAct : Bool) := if privateAct then "incense" else "robe"
abbrev bloodRemedy (known warned : Bool) := if !known then some "heifer" else if !warned then some "tunic" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 7 = ["על", "מה", "קטורת", "מכפרת", "על", "לשון", "הרע"] ∧
     (words.drop 11).take 7 = ["יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]) ∧
    (speechRemedy true = "incense" ∧ speechRemedy false = "robe") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 9 = ["הא", "דידיע", "מאן", "קטליה", "הא", "דלא", "ידיע", "מאן", "קטליה"] ∧
     (words.drop 46).take 4 = ["במזיד", "ולא", "אתרו", "ביה"] ∧
     (words.drop 57).take 4 = ["הא", "בצינעא", "הא", "בפרהסיא:"]) ∧
    (bloodRemedy k w = some "tunic" ↔ k = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

end Talmud.PrivateSpeechAndTheTwoAtonements
