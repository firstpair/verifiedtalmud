import VerifiedTalmud.Catalog
/-! 8a:1–2. The aligned explanation identifies Rav and Shmuel together in the initial reconstruction. Leave the assignment of the two tests open. The two views differ over accepting a marker seen only from the courtyard. The opening question asks about two situations. This answer addresses the absence of a joint eiruv. With one, 8a:3 introduces the location of the opening instead. -/
namespace Talmud.SeeingTheAlleyFromOnlyOneSide
open Catalog

def paragraph1 : List String := ["ולמאי", "דסליק", "אדעתין", "מעיקרא", "בין", "שעירבו", "ובין", "שלא", "עירבו", "פליגי", "בעירבו", "במאי", "פליגי", "בשלא", "עירבו", "במאי", "פליגי"]
def paragraph2 : List String := ["בשלא", "עירבו", "פליגי", "בנראה", "מבחוץ", "ושוה", "מבפנים"]

def words : List String := paragraph1 ++ paragraph2
abbrev marker1493 (acceptOutside outside inside : Bool) := inside || (acceptOutside && outside)
abbrev issue1493 (joint outside inside : Bool) := !joint && (marker1493 true outside inside != marker1493 false outside inside)
def inPassage (p : Person) : Bool := [«rav»,«shmuel-(amora)»].contains p

theorem textualCase (o i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 7 = ["בשלא", "עירבו", "פליגי", "בנראה", "מבחוץ", "ושוה", "מבפנים"]) ∧
    (marker1493 true o i ≠ marker1493 false o i ↔ o = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

theorem consequence (j o i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["בין", "שעירבו", "ובין", "שלא", "עירבו", "פליגי"] ∧
     (words.drop 17).take 7 = ["בשלא", "עירבו", "פליגי", "בנראה", "מבחוץ", "ושוה", "מבפנים"]) ∧
    (issue1493 j o i = true ↔ j = false ∧ o = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases o <;> cases i <;> decide

end Talmud.SeeingTheAlleyFromOnlyOneSide
