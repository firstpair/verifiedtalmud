import VerifiedTalmud.Catalog
/-! 47a:19–20. The first flag marks the time when adulterers multiplied, the second a husband free of the sin. Rabbi Yoḥanan ben Zakkai stopped the rite, reading Hosea: the wives are not punished when the husbands themselves sin. The flags mark the lives of Yose ben Yoezer and of his colleague of Jerusalem, whom the Mishnah here calls Yose ben Yehuda and who is not linked. With their deaths the clusters ceased. Yoḥanan the High Priest, named in the same paragraph, abolished the tithe declaration. -/
namespace Talmud.BitterWatersAndClustersCeased
open Catalog

def paragraph19 : List String := ["משרבו", "המנאפים", "פסקו", "המים", "המרים", "ורבי", "יוחנן", "בן", "זכאי", "הפסיקן", "שנאמר", "(הושע", "ד,", "יד)", "לא", "אפקוד", "על", "בנותיכם", "כי", "תזנינה", "ועל", "כלותיכם", "כי", "תנאפנה", "כי", "הם", "וגו'"]
def paragraph20 : List String := ["משמת", "יוסי", "בן", "יועזר", "איש", "צרידה", "ויוסי", "בן", "יהודה", "איש", "ירושלים", "בטלו", "האשכלות", "שנאמר", "(מיכה", "ז,", "א)", "אין", "אשכול", "לאכול", "בכורה", "אותה", "נפשי", "יוחנן", "כהן", "גדול", "העביר", "הודיית", "המעשר", "אף", "הוא", "בטל", "את", "המעוררין", "ואת", "הנוקפין"]

def words : List String := paragraph19 ++ paragraph20
abbrev watersGiven (adulterersMany husbandInnocent : Bool) := !adulterersMany && husbandInnocent
abbrev clustersRemain (yoseBenYoezerAlive colleagueAlive : Bool) := yoseBenYoezerAlive && colleagueAlive

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 6).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «yose-b-yoezer» then decide ((words.drop 28).take 3 = ["יוסי", "בן", "יועזר"]) else
  if p = «yochanan-the-high-priest» then decide ((words.drop 50).take 3 = ["יוחנן", "כהן", "גדול"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 0).take 5 = ["משרבו", "המנאפים", "פסקו", "המים", "המרים"]) ∧
    (watersGiven true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 27).take 6 = ["משמת", "יוסי", "בן", "יועזר", "איש", "צרידה"]) ∧
    (clustersRemain false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BitterWatersAndClustersCeased
