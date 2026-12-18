import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:16–17. Count three tannaitic teachings and two amoraic ones. Each of length, width and height is one handbreadth; the sum only counts the three dimensions. -/
namespace Talmud.HandbreadthTeachings
open Catalog

def paragraph16 : List String := ["אמר", "רבי", "חנינא", "בר", "פפא", "דריש", "שילא", "איש", "כפר", "תמרתא", "תלת", "מתניתא", "ותרתי", "שמעתתא", "שיעורא", "טפח", "תרתי", "חדא", "היא", "אמר", "אביי", "אימא", "אמר", "רבי", "חייא", "אזוב", "טפח"]
def paragraph17 : List String := ["ותו", "ליכא", "והאיכא", "טפח", "על", "טפח", "על", "רום", "טפח", "מרובע", "מביא", "את", "הטומאה", "וחוצץ", "בפני", "הטומאה"]

def words : List String := paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 2).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 23).take 2 = ["רבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «sheila-of-kefar-temarta» then decide ((paragraph16.drop 6).take 4 = ["שילא", "איש", "כפר", "תמרתא"]) else
  false

theorem textualCase (m s : Nat) :
    (participant «sheila-of-kefar-temarta» = true) ∧
    ((inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 4 = ["תלת", "מתניתא", "ותרתי", "שמעתתא"]) ∧
    (m = 3 → s = 2 → m + s = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l w h : Nat) :
    (participant «sheila-of-kefar-temarta» = true) ∧
    ((inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 6 = ["טפח", "על", "טפח", "על", "רום", "טפח"]) ∧
    (l = 1 → w = 1 → h = 1 → l + w + h = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HandbreadthTeachings
