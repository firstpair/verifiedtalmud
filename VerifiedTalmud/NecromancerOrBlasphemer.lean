import VerifiedTalmud.Catalog
/-! 3b:26–27. The flag marks a case whose rule would be assumed without the list. Rava objects that burning incense to a demon is idolatry. A case is separate only when it does not coincide with idolatry. -/
namespace Talmud.NecromancerOrBlasphemer
open Catalog

def paragraph26 : List String := ["וליתני", "בעל", "אוב", "ולא", "ליתני", "מגדף", "מגדף", "איצטריך", "ליה", "סד\"א", "הואיל", "וכתיב", "כרת", "דיליה", "במקום", "קרבן", "אימא", "מודה", "ליה", "לרבי", "עקיבא", "קמ\"ל", "דלא"]
def paragraph27 : List String := ["עולא", "אמר", "בעל", "אוב", "דקתני", "במקטר", "לשד", "מתקיף", "לה", "רבא", "א\"כ", "היינו", "עובד", "עבודת", "כוכבים", "אלא", "אמר", "רבא", "מקטר", "לשד", "ע\"מ", "לחברו"]

def words : List String := paragraph26 ++ paragraph27
abbrev needsListing (obvious : Bool) := !obvious
abbrev distinct (sameAsIdolatry : Bool) := !sameAsIdolatry

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 23).take 1 = ["עולא"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 1 = ["עקיבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 3 = ["מגדף", "איצטריך", "ליה"]) ∧
    (needsListing o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 4 = ["היינו", "עובד", "עבודת", "כוכבים"]) ∧
    (distinct s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NecromancerOrBlasphemer
