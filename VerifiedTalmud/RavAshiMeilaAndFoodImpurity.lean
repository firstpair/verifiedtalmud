import VerifiedTalmud.Catalog
/-! 102a:14–16. Misuse depends on sanctity, food impurity on being food. The first flag marks that misuse follows sanctity, the second that impurity follows food status. Wherever the blood could be sprinkled if one wished, it counts as food. The first flag marks that ability, the second actual sprinkling. -/
namespace Talmud.RavAshiMeilaAndFoodImpurity
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "רב", "אשי", "מעילה", "אטומאה", "קא", "רמית"]
def paragraph15 : List String := ["מעילה", "משום", "קדושה", "ולאו", "קדושה", "היא", "לבתר", "דפקעה", "לה", "קדושתיה", "במאי", "הדרא", "רכבא", "לה"]
def paragraph16 : List String := ["טומאה", "משום", "אוכלא", "ולאו", "(משום)", "אוכלא", "היא", "כל", "היכא", "דאי", "בעי", "זריק", "מצי", "זריק", "ליה", "משוי", "ליה", "אוכלא", "ומטמא", "טומאת", "אוכלין", "היכא", "דאי", "בעי", "(מצי)", "זריק", "לא", "מצי", "זריק", "לא", "משוי", "ליה", "אוכלא", "[ולא]", "מטמא", "טומאת", "אוכלין"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev reasonsDiffer (meilaBySanctity impurityByFood : Bool) := meilaBySanctity && impurityByFood
abbrev countsAsFood (couldSprinkleIfWished sprinkled : Bool) := couldSprinkleIfWished || sprinkled

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["מעילה", "אטומאה", "קא", "רמית"]) ∧
    (reasonsDiffer true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 29).take 11 = ["כל", "היכא", "דאי", "בעי", "זריק", "מצי", "זריק", "ליה", "משוי", "ליה", "אוכלא"]) ∧
    (countsAsFood true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavAshiMeilaAndFoodImpurity
