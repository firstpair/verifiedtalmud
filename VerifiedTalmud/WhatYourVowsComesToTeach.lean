import VerifiedTalmud.Catalog
/-! 17a:17–18. What the verse comes to teach, since a rule derivable a fortiori needs no verse. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. The flags mark a derivable rule and a new rule. Eating outside the wall, before the sprinkling, after it by a non-priest, and outside the curtains: four, so the verse comes for a new rule. -/
namespace Talmud.WhatYourVowsComesToTeach
open Catalog

def paragraph17 : List String := ["(דברים", "יב,", "יז)", "נדריך", "זו", "עולה", "אמר", "ר\"ש", "מה", "בא", "זה", "ללמדנו"]
def paragraph18 : List String := ["אם", "לאוכלן", "חוץ", "לחומה", "ק\"ו", "ממעשר", "אם", "לפני", "זריקה", "קל", "וחומר", "מתודה", "ושלמים", "אם", "לאחר", "זריקה", "ק\"ו", "מבכור", "אם", "חוץ", "לקלעים", "קל", "וחומר", "מחטאת", "ואשם", "הא", "לא", "בא", "הכתוב"]

def words : List String := paragraph17 ++ paragraph18
abbrev verseNeeded (derivable newRule : Bool) : Bool := newRule || !derivable
abbrev aFortioriCases : List String := ["outside the wall", "before sprinkling", "after sprinkling", "outside the curtains"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["מה", "בא", "זה", "ללמדנו"]) ∧
    (verseNeeded true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 4 = ["הא", "לא", "בא", "הכתוב"]) ∧
    (aFortioriCases.length = 4 ∧ verseNeeded true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatYourVowsComesToTeach
