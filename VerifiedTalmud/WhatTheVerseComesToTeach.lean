import VerifiedTalmud.Catalog
/-! 17a:15–16. On the verse “your herd and your flock”, read as the sin and guilt offerings, Rabbi Shimon asks what it comes to teach. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. Eating outside the wall, before sprinkling and after sprinkling are each derived a fortiori, three cases; so the verse comes only for one who eats sin or guilt offerings outside the curtains even after the sprinkling. -/
namespace Talmud.WhatTheVerseComesToTeach
open Catalog

def paragraph15 : List String := ["(דברים", "יב,", "יז)", "בקרך", "וצאנך", "זו", "חטאת", "ואשם", "אמר", "רבי", "שמעון", "מה", "בא", "זה", "ללמדנו"]
def paragraph16 : List String := ["אם", "לאוכלן", "חוץ", "לחומה", "קל", "וחומר", "ממעשר", "אם", "לפני", "זריקה", "קל", "וחומר", "מתודה", "ושלמים", "אם", "לאחר", "זריקה", "קל", "וחומר", "מבכור", "הא", "לא", "בא", "הכתוב", "אלא", "לאוכל", "מחטאת", "ואשם", "אפילו", "לאחר", "זריקה", "חוץ", "לקלעים", "שהוא", "לוקה"]

def words : List String := paragraph15 ++ paragraph16
abbrev aFortiori : List String := ["outside the wall: from tithe", "before sprinkling: from thanks and peace offerings", "after sprinkling: from the firstborn"]
abbrev newTeaching (p : Person) : Bool := decide (p = «shimon-bar-yochai») && decide (aFortiori.length = 3)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["אמר", "רבי", "שמעון", "מה", "בא", "זה", "ללמדנו"]) ∧
    (newTeaching «shimon-bar-yochai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 8 = ["הא", "לא", "בא", "הכתוב", "אלא", "לאוכל", "מחטאת", "ואשם"]) ∧
    (aFortiori.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheVerseComesToTeach
