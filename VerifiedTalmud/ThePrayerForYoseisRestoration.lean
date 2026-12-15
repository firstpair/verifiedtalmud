import VerifiedTalmud.Catalog
/-! 3b:11. Yosei is identified by the visitor introduced earlier in this episode. Compare the opening of the petition with the preceding description. Check that the verb within the petition differs from the narrative conclusion and precedes it. -/
namespace Talmud.ThePrayerForYoseisRestoration
open Catalog

def words : List String := ["תנא", "לאחר", "שנתיישבה", "דעתו", "אמר", "יהי", "רצון", "שיחזרו", "עיני", "יוסי", "למקומן", "וחזרו"]

abbrev at56 (w : String) := words.idxOf w
abbrev returned56 := words.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-dormasqit» then decide ((words.drop 9).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-dormasqit» = true ∧
     (words.drop 1).take 10 = ["לאחר", "שנתיישבה", "דעתו", "אמר", "יהי", "רצון", "שיחזרו", "עיני", "יוסי", "למקומן"]) ∧
    (at56 "שנתיישבה" < at56 "יהי" ∧ at56 "יהי" < at56 "יוסי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-dormasqit» = true ∧
     (words.drop 7).take 5 = ["שיחזרו", "עיני", "יוסי", "למקומן", "וחזרו"]) ∧
    (returned56 = some "וחזרו" ∧ at56 "שיחזרו" < at56 "וחזרו") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePrayerForYoseisRestoration
