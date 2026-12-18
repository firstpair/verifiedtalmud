import VerifiedTalmud.Catalog
/-! 43a:10. In the heavenly reading of Shammai’s report from Haggai at 43a:8, both judgments are positive. Natural numbers indicate rank alone. Rank zero denotes exemption. The first tanna retains a lesser degree of responsibility. -/
namespace Talmud.DegreesOfHeavenlyJudgment
open Catalog

def words : List String := ["מכלל", "דת\"ק", "סבר", "אפילו", "מדיני", "שמים", "נמי", "פטור", "אלא", "דינא", "רבה", "ודינא", "זוטא", "איכא", "בינייהו"]

def context43ap8 : List String := ["והא", "דתני", "האומר", "לשלוחו", "צא", "הרוג", "את", "הנפש", "הוא", "חייב", "ושולחיו", "פטור", "שמאי", "הזקן", "אומר", "משום", "חגי", "הנביא", "שולחיו", "חייב", "שנא'", "(שמואל", "ב", "יב,", "ט)", "אותו", "הרגת", "בחרב", "בני", "עמון"]
abbrev ordered2061 (lesser greater : Nat) := 0 < lesser ∧ lesser < greater
def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((context43ap8.drop 12).take 2 = ["שמאי", "הזקן"]) else
  if p = «haggai» then decide ((context43ap8.drop 16).take 2 = ["חגי", "הנביא"]) else
  false

theorem textualCase (l g : Nat) :
    (inPassage «shammai» = true ∧
     inPassage «haggai» = true ∧
     (words.drop 8).take 7 = ["אלא", "דינא", "רבה", "ודינא", "זוטא", "איכא", "בינייהו"]) ∧
    (ordered2061 l g → 2 ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold ordered2061
  omega

theorem consequence (l g : Nat) :
    (inPassage «shammai» = true ∧
     inPassage «haggai» = true ∧
     (words.drop 0).take 8 = ["מכלל", "דת\"ק", "סבר", "אפילו", "מדיני", "שמים", "נמי", "פטור"] ∧
     (words.drop 9).take 4 = ["דינא", "רבה", "ודינא", "זוטא"]) ∧
    (l < g → (¬ ordered2061 l g ↔ l = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold ordered2061
  omega

end Talmud.DegreesOfHeavenlyJudgment
