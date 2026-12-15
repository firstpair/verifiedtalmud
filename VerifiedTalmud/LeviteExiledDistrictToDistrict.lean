import VerifiedTalmud.Catalog
/-! 117a:6–7. The first flag marks a Levite, the second that he was exiled within his own district. He goes from district to district, and his own district absorbs him. “In his city of refuge”: a city that already absorbed him; the flags mark that and that he killed again there. -/
namespace Talmud.LeviteExiledDistrictToDistrict
open Catalog

def paragraph6 : List String := ["מכאן", "אמרו", "בן", "לוי", "שהרג", "גולה", "מפלך", "לפלך", "ואם", "גלה", "לפלכו", "פלכו", "קולטו"]
def paragraph7 : List String := ["מאי", "קרא", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "(במדבר", "לה,", "כח)", "כי", "בעיר", "מקלטו", "ישב", "עיר", "שקלטתו", "כבר:"]

def words : List String := paragraph6 ++ paragraph7
abbrev ownDistrictAbsorbs (levite exiledWithinIt : Bool) : Bool := levite && exiledWithinIt
abbrev cityAbsorbsAgain (alreadyAbsorbed killedAgain : Bool) : Bool := alreadyAbsorbed && killedAgain

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 16).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 2).take 11 = ["בן", "לוי", "שהרג", "גולה", "מפלך", "לפלך", "ואם", "גלה", "לפלכו", "פלכו", "קולטו"]) ∧
    (ownDistrictAbsorbs l w = true ↔ l = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (a k : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 28).take 2 = ["עיר", "שקלטתו"]) ∧
    (cityAbsorbsAgain a k = true ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.LeviteExiledDistrictToDistrict
