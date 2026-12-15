import VerifiedTalmud.Catalog
/-! 20a:1. The flags mark that he went into the Temple and that he wrapped himself to pray. Nakdimon entered the Temple sad, wrapped himself and stood in prayer. The flags mark that he entered the bathhouse and that he expected rain that day. He was joyful because he did not expect rain, and so expected the water or its price. -/
namespace Talmud.NakdimonInTheBathhouseAndTheTemple
open Catalog

def words : List String := ["ועכשיו", "ירדו", "גשמים", "נכנס", "לבית", "המרחץ", "בשמחה", "עד", "שהאדון", "נכנס", "בשמחתו", "לבית", "המרחץ", "נקדימון", "נכנס", "לבית", "המקדש", "כשהוא", "עצב", "נתעטף", "ועמד", "בתפלה"]

abbrev prayedSadly (p : Person) (inTemple wrapped : Bool) : Bool := decide (p = «nakdimon») && inTemple && wrapped
abbrev masterJoyful (enteredBath rainExpected : Bool) : Bool := enteredBath && !rainExpected

def inPassage (p : Person) : Bool :=
  if p = «nakdimon» then decide ((words.drop 13).take 1 = ["נקדימון"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «nakdimon» = true ∧
     (words.drop 13).take 9 = ["נקדימון", "נכנס", "לבית", "המקדש", "כשהוא", "עצב", "נתעטף", "ועמד", "בתפלה"]) ∧
    (prayedSadly «nakdimon» t w = true ↔ t = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence (b r : Bool) :
    (inPassage «nakdimon» = true ∧
     (words.drop 3).take 4 = ["נכנס", "לבית", "המרחץ", "בשמחה"]) ∧
    (masterJoyful b r = true ↔ b = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.NakdimonInTheBathhouseAndTheTemple
