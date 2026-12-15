import VerifiedTalmud.Catalog
/-! 16a:18. The school of Rabbi Yishmael (ben Elisha); the model names him. The flags mark that a blemished priest desecrates the service and that a non-priest stands lower than he. If both hold, the non-priest desecrates it all the more. -/
namespace Talmud.SchoolOfRabbiYishmaelFromTheBlemished
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא", "אתיא", "בק\"ו", "מבעל", "מום", "ומה"]

abbrev desecrates (blemishedPriestDesecrates nonPriestLesser : Bool) : Bool := blemishedPriestDesecrates && nonPriestLesser
abbrev school : Person := «rabbi-yishmael-b-elisha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["דבי", "רבי", "ישמעאל", "תנא", "אתיא"]) ∧
    (school = «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 3 = ["מבעל", "מום", "ומה"]) ∧
    (desecrates true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SchoolOfRabbiYishmaelFromTheBlemished
