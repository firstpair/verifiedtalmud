import VerifiedTalmud.Catalog
/-! 129b:10–11. The first flag selects Rabbi Meir’s view, the second says the person died. While he lives the limb is pure; after death Rabbi Meir rules it impure as a limb from the living, and Rabbi Shimon rules it pure. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. Code 1 is impurity as a limb from the living, 2 as a limb from the dead. Whether or not death severs the limb, some ground of impurity applies, and the two branches give different grounds. -/
namespace Talmud.HangingLimbOfAPersonWhoDied
open Catalog

def paragraph10 : List String := ["מתני׳", "האבר", "והבשר", "המדולדלין", "באדם", "טהורים", "מת", "האדם", "הבשר", "טהור", "האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואינו", "מטמא", "משום", "אבר", "מן", "המת", "דברי", "ר'", "מאיר", "ורבי", "שמעון", "מטהר:"]
def paragraph11 : List String := ["גמ׳", "ורבי", "שמעון", "מה", "נפשך", "אי", "מיתה", "עושה", "ניפול", "ליטמא", "משום", "אבר", "מן", "החי", "ואי", "אין", "מיתה", "עושה", "ניפול", "ליטמא", "משום", "אבר", "מן", "המת"]

def words : List String := paragraph10 ++ paragraph11
abbrev limbImpure (meirView died : Bool) := meirView && died
abbrev impurityGround (deathSevers : Bool) : Nat := if deathSevers then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 4 = ["ורבי", "שמעון", "מה", "נפשך"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 12 = ["האבר", "מטמא", "משום", "אבר", "מן", "החי", "ואינו", "מטמא", "משום", "אבר", "מן", "המת"]) ∧
    (limbImpure m d = true ↔ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 9 = ["אי", "מיתה", "עושה", "ניפול", "ליטמא", "משום", "אבר", "מן", "החי"]) ∧
    (impurityGround s ≠ 0 ∧ impurityGround true ≠ impurityGround false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HangingLimbOfAPersonWhoDied
