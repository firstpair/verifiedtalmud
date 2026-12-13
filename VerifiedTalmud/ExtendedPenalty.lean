import VerifiedTalmud.Catalog
/-! 13b:10. Rabbi Yishmael distinguishes two pecuniary combinations from the two corporal penalties. -/
namespace Talmud.ExtendedPenalty
open Catalog

def words : List String := ["ור'", "ישמעאל", "הני", "מילי", "מיתה", "וממון", "או", "מלקות", "וממון", "אבל", "מיתה", "ומלקות", "מיתה", "אריכתא", "היא"]

def pairs (p : Person) := if p = «rabbi-yishmael-b-elisha» then [4,7,10].map (fun i => (words.drop i).take 2) else []
theorem monetary : ((pairs «rabbi-yishmael-b-elisha»).filter (fun xs => xs.contains "וממון")) =
    [["מיתה","וממון"],["מלקות","וממון"]] := by decide
theorem single : (pairs «rabbi-yishmael-b-elisha»).getLast? = some ["מיתה","ומלקות"] ∧
    words.drop 12 = ["מיתה","אריכתא","היא"] := by decide

end Talmud.ExtendedPenalty
