import VerifiedTalmud.Catalog
/-! 86a:7. The shared phrase and the direction of the analogy in Rabbi Yoḥanan’s report. -/
namespace Talmud.BonesAnalogy
open Catalog

def words : List String := ["סבר", "לה", "כי", "הא", "דאמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "נאמר", "(ויקרא", "ז,", "ז)", "לו", "יהיה", "בעולה", "ונאמר", "(ויקרא", "ז,", "ז)", "לו", "יהיה", "באשם", "מה", "אשם", "עצמותיו", "מותרין", "אף", "עולה", "עצמות", "מותרין"]

def reports (a b : Person) := if a = «rabbi-yochanan-b-napacha» ∧ b = «rabbi-yishmael-b-elisha» then words else []
theorem common : ((reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).drop 14).take 2 = ["לו","יהיה"] ∧
    ((reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).drop 14).take 2 = ((reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).drop 21).take 2 := by decide
theorem direction : ((reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).drop 24).take 2 = ["מה","אשם"] ∧
    ((reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).drop 28).take 2 = ["אף","עולה"] ∧
    [27,31].filterMap (fun i => (reports «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»)[i]?) = ["מותרין","מותרין"] := by decide

end Talmud.BonesAnalogy
