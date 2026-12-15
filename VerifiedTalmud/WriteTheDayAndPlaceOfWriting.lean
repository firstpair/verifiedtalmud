import VerifiedTalmud.Catalog
/-! 172a:2–3. The flag marks that the scribe knows the day of acquisition. He writes that day; otherwise he writes the day of writing, so that the deed does not look false. The speaker, Rava bar Rav Sheila, is left unnamed: the catalog has only rava-b-sheila (רבא בר שילא). The first number is the place where the scribe sits, the second where the matter was given over to him. They write the place where they are writing, even if the instructions were given elsewhere. -/
namespace Talmud.WriteTheDayAndPlaceOfWriting
open Catalog

def paragraph2 : List String := ["אמר", "להו", "רבא", "בר", "רב", "שילא", "להנהו", "כתבי", "שטרא", "אקניאתא", "כי", "כתביתו", "שטרי", "אקניאתא", "אי", "ידעיתו", "יומא", "דקניתו", "ביה", "כתבו", "ואי", "לא", "כתבו", "יומא", "דקיימיתו", "ביה", "כי", "היכי", "דלא", "מתחזי", "כשקרא"]
def paragraph3 : List String := ["אמר", "להו", "רב", "לספריה", "וכן", "אמר", "להו", "רב", "הונא", "לספריה", "כי", "קיימיתו", "בשילי", "כתבו", "בשילי", "ואע\"ג", "דמסירן", "לכו", "מילי", "בהיני", "כי", "קיימיתו", "בהיני", "כתבו", "בהיני", "ואף", "על", "גב", "דמסירן", "לכו", "מילי", "בשילי"]

def words : List String := paragraph2 ++ paragraph3
abbrev dateWritten (knowsDay : Bool) (acquired written : Nat) : Nat := if knowsDay then acquired else written
abbrev placeWritten (sittingIn instructedIn : Nat) : Nat := sittingIn

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 31).take 3 = ["אמר", "להו", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 38).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 6 = ["אי", "ידעיתו", "יומא", "דקניתו", "ביה", "כתבו"]) ∧
    (dateWritten true 3 7 = 3 ∧ dateWritten false 3 7 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 41).take 5 = ["כי", "קיימיתו", "בשילי", "כתבו", "בשילי"]) ∧
    (placeWritten a b = a) := by
  refine ⟨by decide, ?_⟩
  unfold placeWritten
  omega

end Talmud.WriteTheDayAndPlaceOfWriting
