import VerifiedTalmud.Catalog
/-! 42b:6–7. The flags mark food of teruma or sacred offerings and a chain of contact from one person to another. Through a person-to-person chain it counts for teruma and offerings but not for a nazirite. Rabbi Yannai spoke of a person touching a person; a person still touching the corpse itself is connected for every purpose. -/
namespace Talmud.ConnectedImpurityPersonAndCorpse
open Catalog

def paragraph6 : List String := ["וטומאה", "בחיבורין", "דאורייתא", "הא", "אמר", "רב", "יצחק", "בר", "יוסף", "א\"ר", "ינאי", "לא", "אמרו", "טומאה", "בחיבורין", "אלא", "לתרומה", "וקדשים", "אבל", "לנזיר", "ועושה", "פסח", "לא", "ואי", "אמרת", "דאורייתא", "מאי", "שנא"]
def paragraph7 : List String := ["כאן", "בחיבורי", "אדם", "באדם", "כאן", "בחיבורי", "אדם", "במת"]

def words : List String := paragraph6 ++ paragraph7
abbrev connectionCounts (forTerumaOrSacred personToPerson : Bool) := forTerumaOrSacred || !personToPerson

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 5).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yannai» then decide ((words.drop 10).take 1 = ["ינאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 7 = ["לא", "אמרו", "טומאה", "בחיבורין", "אלא", "לתרומה", "וקדשים"]) ∧
    (connectionCounts false true = false ∧ connectionCounts true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 32).take 4 = ["כאן", "בחיבורי", "אדם", "במת"]) ∧
    (connectionCounts t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConnectedImpurityPersonAndCorpse
