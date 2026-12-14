import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 65a:3–4. The first flag marks a complete corpse, the second one laid in the manner of burial. An incomplete corpse has no surrounding earth. They were not laid in the manner of burial, so they have neither surrounding earth nor a graveyard status. -/
namespace Talmud.IncompleteCorpseAndReversedBodies
open Catalog

def paragraph3 : List String := ["תני", "עולא", "בר", "חנינא", "מת", "שחסר", "אין", "לו", "תפוסה", "ולא", "שכונת", "קברות", "וכל", "הני", "מ\"ט", "לא", "אמרינן", "דילמא", "עובד", "כוכבים", "הוא:"]
def paragraph4 : List String := ["מצא", "שנים", "ראשו", "של", "זה", "בצד", "מרגלותיו", "של", "זה", "וראשו", "של", "זה", "בצד", "מרגלותיו", "של", "זה", "אין", "להן", "תפוסה", "ולא", "שכונת", "קברות", "מצא", "שלשה", "האחד", "ידוע", "ושנים", "תחילה", "או", "שנים", "תחילה", "ושנים", "ידועים", "אין", "להם", "תפוסה", "ואין", "להם", "שכונת", "קברות"]

def words : List String := paragraph3 ++ paragraph4
abbrev surroundingEarth (complete laidAsBurial : Bool) := complete && laidAsBurial

def inPassage (p : Person) : Bool :=
  if p = «ulla-b-hanina» then decide ((words.drop 1).take 3 = ["עולא", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «ulla-b-hanina» = true ∧
     (words.drop 4).take 5 = ["מת", "שחסר", "אין", "לו", "תפוסה"]) ∧
    (surroundingEarth false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla-b-hanina» = true ∧
     (words.drop 23).take 7 = ["ראשו", "של", "זה", "בצד", "מרגלותיו", "של", "זה"]) ∧
    (surroundingEarth true false = false ∧ surroundingEarth true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncompleteCorpseAndReversedBodies
