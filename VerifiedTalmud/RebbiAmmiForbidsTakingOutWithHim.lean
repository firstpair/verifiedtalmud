import VerifiedTalmud.Catalog
/-! 4:3:4. The first flag says Rebbi Ammi’s ruling applies, the second that one takes out together with the other person. He taught that taking out with him is forbidden. The context is the Sabbatical-year rules of the chapter; the model records only the ruling. Only taking out together with him is forbidden; acting alone is unaffected by the ruling. -/
namespace Talmud.RebbiAmmiForbidsTakingOutWithHim
open Catalog

def words : List String := ["הוֹרֵי", "רִבִּי", "אִמִּי", "לִרְדּוֹת", "עִמּוֹ", "אָסוּר."]

abbrev mayJoin (ammiRuling withHim : Bool) : Bool := !(ammiRuling && withHim)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["רִבִּי", "אִמִּי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 3 = ["הוֹרֵי", "רִבִּי", "אִמִּי"]) ∧
    (mayJoin true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 2 = ["לִרְדּוֹת", "עִמּוֹ"]) ∧
    (mayJoin r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RebbiAmmiForbidsTakingOutWithHim
