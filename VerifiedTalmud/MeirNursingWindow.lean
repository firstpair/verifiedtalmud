import VerifiedTalmud.Catalog
/-! 7b:2. Model completed hours within the preceding day and cap the count at the elapsed observation interval. The sages’ present-only window has zero retrospective length. Any positive elapsed interval separates the two calculations. -/
namespace Talmud.MeirNursingWindow
open Catalog

def words : List String := ["איזו", "היא", "בתולה", "כל", "שלא", "ראתה", "דם", "מימיה", "אע\"פ", "שנשואה", "מעוברת", "משיודע", "עוברה", "מניקה", "עד", "שתגמול", "את", "בנה", "נתנה", "בנה", "למניקה", "גמלתו", "או", "מת", "ר\"מ", "אומר", "מטמאה", "מעת", "לעת", "וחכ\"א", "דיה", "שעתה"]

def lookback (earlier now : Nat) : Nat := min 24 (now - earlier)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 11 = ["נתנה", "בנה", "למניקה", "גמלתו", "או", "מת", "ר\"מ", "אומר", "מטמאה", "מעת", "לעת"]) ∧
    (lookback a b = 24 ↔ a+24 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold lookback
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 3 = ["וחכ\"א", "דיה", "שעתה"]) ∧
    (lookback a b ≠ 0 ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold lookback
  omega

end Talmud.MeirNursingWindow
