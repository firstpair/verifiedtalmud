import VerifiedTalmud.Catalog
/-! 18b:1. The first flag marks rings encircling most of the windpipe, the second a knife diverted above the ring, the third Rabbi Ḥanina ben Antigonus’s testimony. Such slaughter is valid. The flags are as before. The baraita invalidates a diverted slaughter; he testified that it is valid. -/
namespace Talmud.DivertedKnifeAboveTheRing
open Catalog

def words : List String := ["השוחט", "בשאר", "טבעות", "אע\"פ", "שאין", "מקיפות", "את", "כל", "הקנה", "הואיל", "ומקיפות", "את", "רוב", "הקנה", "שחיטתו", "כשרה", "ומוגרמת", "פסולה", "העיד", "רבי", "חנינא", "בן", "אנטיגנוס", "על", "מוגרמת", "שהיא", "כשרה"]

abbrev validSlaughter (majorityRings divertedAbove followsHanina : Bool) : Bool := majorityRings && (!divertedAbove || followsHanina)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 18).take 5 = ["העיד", "רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 9).take 7 = ["הואיל", "ומקיפות", "את", "רוב", "הקנה", "שחיטתו", "כשרה"]) ∧
    (validSlaughter true false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 23).take 4 = ["על", "מוגרמת", "שהיא", "כשרה"]) ∧
    (validSlaughter true true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DivertedKnifeAboveTheRing
