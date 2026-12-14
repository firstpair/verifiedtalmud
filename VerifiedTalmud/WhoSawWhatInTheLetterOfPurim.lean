import VerifiedTalmud.Catalog
/-! 19a:14–17. Opinion 0 requires reading the whole Megilla, opinion 1 from “There was a certain Jew”, opinion 2 from “After these things”. Rav Huna reads “what they saw” for the first as what Ahasuerus saw when he used the Temple vessels; what befell them was that he killed Vashti. Rav Huna says the view starting at “There was a certain Jew” reads it as what Mordecai saw, being zealous against Haman, and the view starting at “After these things” as what Haman saw when he became incensed with all the Jews. -/
namespace Talmud.WhoSawWhatInTheLetterOfPurim
open Catalog

def paragraph14 : List String := ["רב", "הונא", "אמר", "מהכא", "ומה", "ראו", "על", "ככה", "ומה", "הגיע", "אליהם"]
def paragraph15 : List String := ["מ\"ד", "כולה", "מה", "ראה", "אחשורוש", "שנשתמש", "בכלים", "של", "בית", "המקדש", "על", "ככה", "משום", "דחשיב", "שבעים", "שנין", "ולא", "איפרוק", "ומה", "הגיע", "אליהם", "דקטל", "ושתי"]
def paragraph16 : List String := ["ומ\"ד", "מאיש", "יהודי", "מה", "ראה", "מרדכי", "דאיקני", "בהמן", "על", "ככה", "דשוי", "נפשיה", "ע\"ז", "ומה", "הגיע", "אליהם", "דאתרחיש", "ניסא"]
def paragraph17 : List String := ["ומ\"ד", "מאחר", "הדברים", "האלה", "מה", "ראה", "המן", "שנתקנא", "בכל", "היהודים", "על", "ככה", "משום", "דמרדכי", "לא", "יכרע", "ולא", "ישתחוה", "ומה", "הגיע", "אליהם", "ותלו", "אותו", "ואת", "בניו", "על", "העץ"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev seer (start : Nat) : Person := if start = 0 then «ahasuerus» else if start = 1 then «mordekhai» else «haman»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["רב", "הונא", "אמר", "מהכא"]) else
  if p = «ahasuerus» then decide ((words.drop 13).take 3 = ["מה", "ראה", "אחשורוש"]) else
  if p = «vashti» then decide ((words.drop 32).take 2 = ["דקטל", "ושתי"]) else
  if p = «mordekhai» then decide ((words.drop 37).take 3 = ["מה", "ראה", "מרדכי"]) else
  if p = «haman» then decide ((words.drop 56).take 3 = ["מה", "ראה", "המן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «vashti» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 13).take 8 = ["מה", "ראה", "אחשורוש", "שנשתמש", "בכלים", "של", "בית", "המקדש"]) ∧
    (seer 0 = «ahasuerus») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «vashti» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 56).take 6 = ["מה", "ראה", "המן", "שנתקנא", "בכל", "היהודים"]) ∧
    (seer 1 = «mordekhai» ∧ seer 2 = «haman» ∧ seer 1 ≠ seer 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoSawWhatInTheLetterOfPurim
