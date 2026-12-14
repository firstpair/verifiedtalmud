import VerifiedTalmud.Catalog
/-! 20b:4. It grazes until it develops a blemish. Sale follows the blemish. A true flag marks the first view. The printed text gives the name Eliezer again for the third opinion, which is not modeled. -/
namespace Talmud.GuiltOfferingSubstituteFate
open Catalog

def words : List String := ["מתני׳", "תמורת", "אשם", "ולד", "תמורה", "ולדן", "ולד", "ולדן", "עד", "סוף", "כל", "העולם", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיו", "לנדבה", "רבי", "אליעזר", "אומר", "ימותו", "ורבי", "אליעזר", "אומר", "יביא", "בדמיה", "עולות"]

abbrev sold (blemished : Bool) := blemished
abbrev survives (firstView : Bool) := firstView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 1 = ["אליעזר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 7 = ["ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיו", "לנדבה"]) ∧
    (sold b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 4 = ["רבי", "אליעזר", "אומר", "ימותו"]) ∧
    (survives a ≠ survives b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GuiltOfferingSubstituteFate
