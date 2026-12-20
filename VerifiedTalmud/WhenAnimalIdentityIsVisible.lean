import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatThePreparationShows
/-! 3a:13–15, 3a:16–18, 3a:19, 3a:20. A ruler’s male goat creates an overlap. Even eliminating that overlap leaves the separate answer that observers do not generally attend to the distinction. Retain Rabbi Shimon’s visible-evidence criterion. Separate the overlap among guilt offerings from visual ambiguity. With a binary age classification, either apparent age can come from either actual age exactly when both directions of resemblance are admitted. Represent taking the goat for a dark ram as the alternative identification. Even an attentive viewer needs the alternative ruled out to use this cue. Neither stated destination admits cattle. The response concedes a distinguishing cue in this case, so the following side limits the earlier comparison to most offerings. -/
namespace Talmud.WhenAnimalIdentityIsVisible
open Catalog

def paragraph13 : List String := ["אלא", "מעתה", "עולה", "ששחט", "לשם", "חטאת", "תרצה", "דהאי", "זכר", "והאי", "נקבה", "כיון", "דאיכא", "שעיר", "נשיא", "דזכר", "הוא", "לא", "ידיע"]
def paragraph14 : List String := ["אמר", "לשם", "חטאת", "יחיד", "מאי", "איכא", "למימר", "ותו", "חטאת", "יחיד", "ששחטה", "לשם", "עולה", "תרצה", "דחטאת", "נקבה", "ועולה", "זכר", "מיכסיא", "באליה"]
def paragraph15 : List String := ["התינח", "היכא", "דאייתי", "כבשה", "אייתי", "שעירה", "מאי", "איכא", "למימר", "אלא", "בין", "זכרים", "לנקבות", "לאו", "אדעתייהו", "דאינשי"]
def paragraph16 : List String := ["פסח", "ששחטו", "לשם", "אשם", "לירצי", "דהאי", "בן", "שנה", "והאי", "בן", "שתים", "כיון", "דאיכא", "אשם", "נזיר", "ואשם", "מצורע", "לא", "פסיקא", "ליה"]
def paragraph17 : List String := ["אמר", "לשום", "אשם", "גזילות", "ולשום", "אשם", "מעילות", "מאי", "איכא", "למימר", "ותו", "אשם", "גזילות", "ואשם", "מעילות", "ששחטן", "לשום", "פסח", "לירצו", "דפסח", "בן", "שנה", "והני", "בן", "שתי", "שנים"]
def paragraph18 : List String := ["אלא", "בין", "בן", "שנה", "לבין", "בן", "שתי", "שנים", "לאו", "אדעתייהו", "דאינשי", "דאיכא", "בן", "שנה", "דמיחזי", "כבן", "שתים", "ואיכא", "בן", "שתים", "דמיחזי", "כבן", "שנה"]
def paragraph19 : List String := ["שעיר", "ששחטו", "לשום", "אשם", "לירצי", "דהאי", "צמר", "והאי", "שיער", "אמרי", "דיכרא", "אוכמא", "הוא"]
def paragraph20 : List String := ["עגל", "ופר", "ששחטן", "לשום", "פסח", "ואשם", "לירצו", "דעגל", "ופר", "בפסח", "ואשם", "ליכא", "אין", "הכי", "נמי"]
def context3ap12 : List String := ["לרבנן", "ה\"נ", "לר\"ש", "כיון", "דאמר", "ר\"ש", "אף", "ידי", "נדרו", "יצא", "אלמא", "קביעותא", "דמנא", "ולא", "כלום", "הוא", "ולא", "שנא", "אמר", "זו", "ולא", "שנא", "אמר", "עלי"]
def context3bp1 : List String := ["ומאי", "זבחים", "רוב", "זבחים"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20

open WhatThePreparationShows
def informative (confusable overlooked : Bool) := !confusable && !overlooked
def fits (look old : Bool) := look == old
def canLook (look old ambiguous : Bool) := fits look old || ambiguous

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context3ap12.drop 3).take 3 = ["כיון", "דאמר", "ר\"ש"]) else
  false

theorem sex (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 8 = ["כיון", "דאיכא", "שעיר", "נשיא", "דזכר", "הוא", "לא", "ידיע"] ∧
     (words.drop 37).take 2 = ["מיכסיא", "באליה"] ∧
     (words.drop 49).take 6 = ["בין", "זכרים", "לנקבות", "לאו", "אדעתייהו", "דאינשי"]) ∧
    (outcome true (informative true o) ≠ outcome true (informative false o) ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem age (l a : Bool) :
    ((words.drop 66).take 9 = ["כיון", "דאיכא", "אשם", "נזיר", "ואשם", "מצורע", "לא", "פסיקא", "ליה"] ∧
     (words.drop 94).take 7 = ["דפסח", "בן", "שנה", "והני", "בן", "שתי", "שנים"] ∧
     (words.drop 112).take 12 = ["דאיכא", "בן", "שנה", "דמיחזי", "כבן", "שתים", "ואיכא", "בן", "שתים", "דמיחזי", "כבן", "שנה"]) ∧
    ((canLook l true a && canLook l false a) = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem coat (c : Bool) :
    ((words.drop 129).take 8 = ["דהאי", "צמר", "והאי", "שיער", "אמרי", "דיכרא", "אוכמא", "הוא"]) ∧
    (recognized true (informative c false) = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem cattle :
    (inPassage «shimon-bar-yochai» = true ∧
     (context3bp1.drop 0).take 4 = ["ומאי", "זבחים", "רוב", "זבחים"] ∧
     (words.drop 137).take 6 = ["עגל", "ופר", "ששחטן", "לשום", "פסח", "ואשם"] ∧
     (words.drop 149).take 3 = ["אין", "הכי", "נמי"]) ∧
    (outcome true (informative false false) = true ∧ outcome true (informative true false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenAnimalIdentityIsVisible
