import VerifiedTalmud.Catalog
/-! 63b:7–8. The first flag marks the thief himself, the second a bailee’s false claim of theft; the second baraita reads the verse of the thief himself, who pays double. If it is not found as he claimed, but he stole it himself, he pays double: twice the value. -/
namespace Talmud.IfTheThiefBeFound
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "אם", "ימצא", "הגנב", "בגנב", "עצמו", "הכתוב", "מדבר", "אתה", "אומר", "בגנב", "עצמו", "או", "אינו", "אלא", "בטוען", "טענת", "גנב", "כשהוא", "אומר", "אם", "לא", "ימצא", "הגנב", "הרי", "טוען", "טענת", "גנב", "אמור", "הא", "מה", "אני", "מקיים", "אם", "ימצא", "הגנב", "בגנב", "עצמו", "הכתוב", "מדבר"]
def paragraph8 : List String := ["דכולי", "עלמא", "מיהת", "אם", "לא", "ימצא", "הגנב", "בטוען", "טענת", "גנב", "כתיב", "מאי", "משמע", "אמר", "רבא", "אם", "לא", "ימצא", "כמה", "שאמר", "אלא", "שהוא", "עצמו", "גנבו", "ישלם", "שנים"]

def words : List String := paragraph7 ++ paragraph8
abbrev paysDouble (thiefHimself falseTheftClaim : Bool) := thiefHimself || falseTheftClaim
abbrev payment (value : Nat) (double : Bool) : Nat := if double then 2 * value else value

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 54).take 3 = ["אמר", "רבא", "אם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["אם", "ימצא", "הגנב", "בגנב", "עצמו", "הכתוב", "מדבר"]) ∧
    (paysDouble true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Nat) (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 61).take 6 = ["אלא", "שהוא", "עצמו", "גנבו", "ישלם", "שנים"]) ∧
    (payment v (paysDouble t true) = 2 * v) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [payment, paysDouble]

end Talmud.IfTheThiefBeFound
