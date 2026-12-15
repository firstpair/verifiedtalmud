import VerifiedTalmud.Catalog
/-! 8b:16. The first flag marks the Persians, the second that Isaiah 13:3 calls them “My consecrated ones”. The verse is read as speaking of them. Those whom the verse calls consecrated are designated for Gehenna; the claim covers the Persians the verse addresses. -/
namespace Talmud.PersiansConsecratedForGehenna
open Catalog

def words : List String := ["(ישעיהו", "יג)", "אני", "צויתי", "למקודשי", "תני", "רב", "יוסף", "אלו", "הפרסיים", "המקודשין", "ומזומנין", "לגיהנם:"]

abbrev forGehenna (persian calledConsecrated : Bool) : Bool := persian && calledConsecrated

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 3 = ["אני", "צויתי", "למקודשי"]) ∧
    (forGehenna true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 2 = ["ומזומנין", "לגיהנם:"]) ∧
    (forGehenna p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PersiansConsecratedForGehenna
