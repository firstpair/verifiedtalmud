import VerifiedTalmud.Catalog
/-! 11a:18. The explanation identifies Rosh HaShana as the festival at the covered moon. Each condition is required for this marker. Represent days by indices. The continuation on 11b supplies the link from the psalm to Joseph. With the festival identified, that link transfers its date to the release. -/
namespace Talmud.JosephAndTheCoveredFestival
open Catalog

def words : List String := ["בראש", "השנה", "יצא", "יוסף", "מבית", "האסורין", "מנלן", "דכתיב", "(תהלים", "פא,", "ד)", "תקעו", "בחדש", "שופר", "(בכסא)", "ליום", "חגנו", "כי", "חק", "לישראל", "הוא", "וגו'"]

abbrev marker211 (festival newMoon : Bool) := festival && newMoon

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «joseph» = true ∧
     (words.drop 11).take 6 = ["תקעו", "בחדש", "שופר", "(בכסא)", "ליום", "חגנו"]) ∧
    (marker211 f n = true ↔ f = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (release psalmDay newYear : Nat) :
    (inPassage «joseph» = true ∧
     (words.drop 0).take 6 = ["בראש", "השנה", "יצא", "יוסף", "מבית", "האסורין"]) ∧
    (release = psalmDay → psalmDay = newYear → release = newYear) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JosephAndTheCoveredFestival
