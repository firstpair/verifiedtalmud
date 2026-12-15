import VerifiedTalmud.Catalog
/-! 9b:14. The flag marks the former generations, those of the First Temple. They asked whether the former or the latter generations were greater. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. Look to the Temple: it was rebuilt after the first destruction and not after the second, so the former were greater. -/
namespace Talmud.LookToTheTempleBuilding
open Catalog

def words : List String := ["שאלו", "את", "רבי", "אלעזר", "ראשונים", "גדולים", "או", "אחרונים", "גדולים", "אמר", "להם", "תנו", "עיניכם", "בבירה", "איכא", "דאמרי", "אמר", "להם", "עידיכם", "בירה"]

abbrev templeRebuiltAfter (former : Bool) : Bool := former
abbrev greater (former : Bool) : Bool := templeRebuiltAfter former

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 5 = ["ראשונים", "גדולים", "או", "אחרונים", "גדולים"]) ∧
    (greater true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 3 = ["תנו", "עיניכם", "בבירה"]) ∧
    (templeRebuiltAfter true = true ∧ templeRebuiltAfter false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LookToTheTempleBuilding
