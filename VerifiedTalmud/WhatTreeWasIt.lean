import VerifiedTalmud.Catalog
/-! 70b:1. The first flag marks that a child cannot call his father and mother until he tastes grain, the second Rabbi Yehuda’s view; with both, grain is what gives knowledge. The first flag marks that they sinned with the fig, the second that they sewed fig leaves; they were mended with the very thing by which they sinned. -/
namespace Talmud.WhatTreeWasIt
open Catalog

def words : List String := ["שאין", "לך", "דבר", "שמביא", "יללה", "לאדם", "אלא", "יין", "ר'", "יהודה", "אומר", "חטה", "היה", "שאין", "התינוק", "יודע", "לקרוא", "אבא", "ואימא", "עד", "שיטעום", "טעם", "דגן", "רבי", "נחמיה", "אומר", "תאנה", "היה", "שבדבר", "שקלקלו", "בו", "נתקנו", "שנאמר", "(בראשית", "ג,", "ז)", "ויתפרו", "עלה", "תאנה"]

abbrev wheatIsKnowledge (childSpeaksAfterGrain : Bool) (followsYehuda : Bool) := followsYehuda && childSpeaksAfterGrain
abbrev mendedBySame (sinnedWithFig sewedFigLeaves : Bool) := sinnedWithFig && sewedFigLeaves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 23).take 3 = ["רבי", "נחמיה", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 13).take 10 = ["שאין", "התינוק", "יודע", "לקרוא", "אבא", "ואימא", "עד", "שיטעום", "טעם", "דגן"]) ∧
    (wheatIsKnowledge c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 28).take 4 = ["שבדבר", "שקלקלו", "בו", "נתקנו"]) ∧
    (mendedBySame s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhatTreeWasIt
