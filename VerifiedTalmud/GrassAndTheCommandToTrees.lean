import VerifiedTalmud.Catalog
/-! 60a:11–12. Hanina bar Pappa introduces the exposition at 60a:10. Represent the grass’s argument by the instruction to trees and the accepted stronger case of naturally intermingling grass. Compare explicit instruction with the inferred reason. This models the exposition only and leaves the subsequent grafting question open. -/
namespace Talmud.GrassAndTheCommandToTrees
open Catalog

def paragraph11 : List String := ["אם", "רצונו", "של", "הקב\"ה", "בערבוביא", "למה", "אמר", "למינהו", "באילנות", "ועוד", "ק\"ו", "ומה", "אילנות", "שאין", "דרכן", "לצאת", "בערבוביא", "אמר", "הקב\"ה", "למינהו", "אנו", "עאכ\"ו"]
def paragraph12 : List String := ["מיד", "כל", "אחד", "ואחד", "יצא", "למינו", "פתח", "שר", "העולם", "ואמר", "יהי", "כבוד", "ה'", "לעולם", "ישמח", "ה'", "במעשיו"]

def words : List String := paragraph11 ++ paragraph12
def context60ap10 : List String := ["דרש", "רבי", "חנינא", "בר", "פפא", "(תהלים", "קד,", "לא)", "יהי", "כבוד", "ה'", "לעולם", "ישמח", "ה'", "במעשיו", "פסוק", "זה", "שר", "העולם", "אמרו", "בשעה", "שאמר", "הקב\"ה", "(בראשית", "א,", "יב)", "למינהו", "באילנות", "נשאו", "דשאים", "קל", "וחומר", "בעצמן"]
abbrev follows1955 (explicit trees stronger : Bool) := explicit || (trees && stronger)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((context60ap10.drop 1).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  false

theorem textualCase (e t s : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 4 = ["למה", "אמר", "למינהו", "באילנות"] ∧
     (words.drop 11).take 6 = ["ומה", "אילנות", "שאין", "דרכן", "לצאת", "בערבוביא"]) ∧
    (follows1955 e t s ≠ e ↔ e = false ∧ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> cases s <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 20).take 2 = ["אנו", "עאכ\"ו"] ∧
     (words.drop 22).take 6 = ["מיד", "כל", "אחד", "ואחד", "יצא", "למינו"]) ∧
    (follows1955 false t s = follows1955 true t s ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.GrassAndTheCommandToTrees
