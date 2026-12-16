import VerifiedTalmud.Catalog
/-! 26a:13. Hizkiyah cites a joint grant. Model the example by movable gifts together with landed property. The verse supplies an example of the combination. Test only whether the cited example of joint acquisition is reproduced. Independent means of acquisition remain outside the comparison. -/
namespace Talmud.TheGiftsTogetherWithFortifiedCities
open Catalog

def words : List String := ["נכסים", "שאין", "להם", "אחריות:", "מנהני", "מילי", "אמר", "חזקיה", "דאמר", "קרא", "(דברי", "הימים", "ב", "כא,", "ג)", "ויתן", "להם", "אביהם", "מתנות", "וגו'", "עם", "ערי", "מצורות", "ביהודה"]

abbrev supports111 (gifts cities : Bool) := gifts && cities

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 7).take 1 = ["חזקיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["נכסים", "שאין", "להם", "אחריות:"] ∧
     (words.drop 6).take 2 = ["אמר", "חזקיה"] ∧
     (words.drop 15).take 4 = ["ויתן", "להם", "אביהם", "מתנות"] ∧
     (words.drop 20).take 4 = ["עם", "ערי", "מצורות", "ביהודה"]) ∧
    (supports111 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g c : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 18).take 6 = ["מתנות", "וגו'", "עם", "ערי", "מצורות", "ביהודה"]) ∧
    (g ≠ c → supports111 g c = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.TheGiftsTogetherWithFortifiedCities
