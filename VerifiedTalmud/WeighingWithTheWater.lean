import VerifiedTalmud.Catalog
/-! 53b:1–2. The flags say whether he weighed with the water itself and whether he diverted his attention from it. Diverting attention decides. -/
namespace Talmud.WeighingWithTheWater
open Catalog

def paragraph1 : List String := ["ששקל", "בהן", "משקלות", "כשרה", "לא", "קשיא", "הא", "בגופן", "הא", "בכנגדן"]
def paragraph2 : List String := ["בגופן", "מעשה", "קא", "עביד", "בהו", "ואי", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "בדיני", "אדם", "נמי", "לחייב", "אלא", "אידי", "ואידי", "בכנגדן", "ולא", "קשיא", "הא", "דאסח", "דעתיה", "הא", "דלא", "אסח", "דעתיה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualified2272 (itself distracted : Bool) := itself || distracted

theorem textualCase  :
    ((words.drop 6).take 4 = ["הא", "בגופן", "הא", "בכנגדן"]) ∧
    (disqualified2272 true false = true ∧ disqualified2272 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 13 = ["אלא", "אידי", "ואידי", "בכנגדן", "ולא", "קשיא", "הא", "דאסח", "דעתיה", "הא", "דלא", "אסח", "דעתיה:"]) ∧
    (disqualified2272 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeighingWithTheWater
