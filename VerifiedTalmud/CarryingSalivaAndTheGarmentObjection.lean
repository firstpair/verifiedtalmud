import VerifiedTalmud.Catalog
/-! 55b:11–12. Follow Reish Lakish’s report about carrying the saliva of a zav even without touching it. Use the proposed limitation for garments as a hypothesis and leave its eventual disposition open. -/
namespace Talmud.CarryingSalivaAndTheGarmentObjection
open Catalog

def paragraph11 : List String := ["ואימר", "הני", "מילי", "במגע", "אבל", "במשא", "לא", "מידי", "דהוה", "אשרץ", "אמר", "ריש", "לקיש", "תנא", "דבי", "רבי", "ישמעאל", "אמר", "קרא", "בטהור", "מה", "שביד", "טהור", "טמאתי", "לך"]
def paragraph12 : List String := ["ואימא", "במשא", "מטמא", "אדם", "ובגדים", "במגע", "אדם", "לטמא", "בגדים", "לא", "לטמא", "מידי", "דהוה", "אמגע", "נבלה"]

def words : List String := paragraph11 ++ paragraph12
abbrev personAffected (contact carried : Bool) := contact || carried
abbrev proposedClothes (carried : Bool) := carried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 15).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 4 = ["במגע", "אבל", "במשא", "לא"] ∧
     (words.drop 10).take 7 = ["אמר", "ריש", "לקיש", "תנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 20).take 5 = ["מה", "שביד", "טהור", "טמאתי", "לך"]) ∧
    (personAffected t c ≠ t ↔ c = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (t c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 5 = ["ואימא", "במשא", "מטמא", "אדם", "ובגדים"] ∧
     (words.drop 30).take 6 = ["במגע", "אדם", "לטמא", "בגדים", "לא", "לטמא"]) ∧
    (personAffected t c ≠ proposedClothes c ↔ t = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.CarryingSalivaAndTheGarmentObjection
