import VerifiedTalmud.Catalog
/-! 50b:7–9. Methods: 0 burning, 1 stoning, 2 strangulation, 3 the sword, ranked as in Rabbi Shimon’s order assumed here. Strangulation is given for wounding a parent and outranks the sword. Rabbi Shimon gives strangulation to subverters, while their followers die by the sword; the subverter’s sin is greater, so strangulation outranks the sword. -/
namespace Talmud.SubverterAndStrangulation
open Catalog

def paragraph7 : List String := ["חנק", "חמור", "מסייף", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומרא", "כדאמרן"]
def paragraph8 : List String := ["אדרבה", "סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונם", "אבד"]
def paragraph9 : List String := ["אמרת", "וכי", "איזה", "כח", "מרובה", "כח", "המדיח", "או", "כח", "הנידח", "הוי", "אומר", "כח", "המדיח", "ותניא", "מדיחי", "עיר", "הנדחת", "בסקילה", "ר\"ש", "אומר", "בחנק"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev severity (method : Nat) : Nat := if method = 0 then 4 else if method = 1 then 3 else if method = 2 then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 43).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["חנק", "חמור", "מסייף", "שכן", "ניתן", "למכה", "אביו", "ואמו"]) ∧
    (severity 3 < severity 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 3 = ["ר\"ש", "אומר", "בחנק"]) ∧
    (severity 2 = 2 ∧ severity 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SubverterAndStrangulation
