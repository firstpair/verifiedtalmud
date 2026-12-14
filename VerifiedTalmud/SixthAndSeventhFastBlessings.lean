import VerifiedTalmud.Catalog
/-! 15a:11. The sixth blessing invokes the One who answered Jonah in the belly of the fish; the seventh the One who answered David and Solomon his son in Jerusalem. David and Solomon his son, one each. -/
namespace Talmud.SixthAndSeventhFastBlessings
open Catalog

def words : List String := ["על", "הששית", "הוא", "אומר", "מי", "שענה", "את", "יונה", "ממעי", "הדגה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "העונה", "בעת", "צרה", "על", "השביעית", "הוא", "אומר", "מי", "שענה", "את", "דוד", "ואת", "שלמה", "בנו", "בירושלים", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "אתה", "ה'", "המרחם", "על", "הארץ:"]

def answeredIn (blessing : Nat) : Person := if blessing = 6 then «jonah» else «king-david»
abbrev answeredSeventh (david solomon : Nat) : Nat := david + solomon

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 6).take 3 = ["את", "יונה", "ממעי"]) else
  if p = «king-david» then decide ((words.drop 30).take 3 = ["את", "דוד", "ואת"]) else
  if p = «king-solomon» then decide ((words.drop 32).take 3 = ["ואת", "שלמה", "בנו"]) else
  false

theorem textualCase  :
    (inPassage «jonah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 4).take 9 = ["מי", "שענה", "את", "יונה", "ממעי", "הדגה", "הוא", "יענה", "אתכם"]) ∧
    (answeredIn 6 = «jonah» ∧ answeredIn 7 = «king-david») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «jonah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 28).take 8 = ["מי", "שענה", "את", "דוד", "ואת", "שלמה", "בנו", "בירושלים"]) ∧
    (a = 1 → b = 1 → answeredSeventh a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold answeredSeventh
  omega

end Talmud.SixthAndSeventhFastBlessings
