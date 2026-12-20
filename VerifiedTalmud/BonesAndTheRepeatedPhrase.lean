import VerifiedTalmud.Catalog
/-! 86a:8. In Rabbi Yoḥanan’s report from Rabbi Yishmael, test this objection only. If the repeated expression is unavailable, the distinction about meat blocks this particular comparison. Treat an available phrase as licensing the analogy despite this difference. No claim about other comparisons lacking the stated feature is needed. -/
namespace Talmud.BonesAndTheRepeatedPhrase
open Catalog

def words : List String := ["מופני", "דאי", "לא", "מופני", "איכא", "למיפרך", "מה", "לאשם", "שכן", "בשרו", "מותר", "לו", "יהיה", "יתירא", "כתיב"]
def context86ap7 : List String := ["סבר", "לה", "כי", "הא", "דאמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "נאמר", "(ויקרא", "ז,", "ז)", "לו", "יהיה", "בעולה", "ונאמר", "(ויקרא", "ז,", "ז)", "לו", "יהיה", "באשם", "מה", "אשם", "עצמותיו", "מותרין", "אף", "עולה", "עצמות", "מותרין"]


def transfer (spare difference : Bool) := spare || !difference

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context86ap7.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context86ap7.drop 8).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem meatObjection (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context86ap7.drop 24).take 8 = ["מה", "אשם", "עצמותיו", "מותרין", "אף", "עולה", "עצמות", "מותרין"] ∧
     (words.drop 6).take 5 = ["מה", "לאשם", "שכן", "בשרו", "מותר"]) ∧
    (transfer false d ≠ transfer true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem availability (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 1 = ["מופני"] ∧
     (words.drop 11).take 4 = ["לו", "יהיה", "יתירא", "כתיב"]) ∧
    (transfer s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BonesAndTheRepeatedPhrase
