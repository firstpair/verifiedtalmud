import VerifiedTalmud.Catalog
/-! 6b:23. Rava needs the verse for a scapegoat that became blemished on Yom Kippur itself; the second flag marks that it was then redeemed onto another goat. The case requires both the blemish on the day and the redemption onto another goat; the first flag marks the blemish. -/
namespace Talmud.ScapegoatBlemishedOnTheDay
open Catalog

def words : List String := ["רבא", "אמר", "לא", "נצרכא", "כגון", "שהומם", "בו", "ביום", "וחיללו", "על", "חבירו"]

abbrev verseNeeded (blemishedThatDay redeemedOntoAnother : Bool) := blemishedThatDay && redeemedOntoAnother

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["רבא", "אמר", "לא", "נצרכא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["כגון", "שהומם", "בו", "ביום"]) ∧
    (verseNeeded true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["וחיללו", "על", "חבירו"]) ∧
    (verseNeeded b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ScapegoatBlemishedOnTheDay
