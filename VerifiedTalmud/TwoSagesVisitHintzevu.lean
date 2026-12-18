import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85a:4. Rav Pappa and Rav Huna son of Rav Yehoshua, two sages, came to the place of Rav Idi bar Avin. The first flag marks a woman of fit lineage, the second a man disqualified from the priesthood. The question is whether fit women are warned against marrying disqualified men, which arises only when both hold. -/
namespace Talmud.TwoSagesVisitHintzevu
open Catalog

def words : List String := ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "איקלעו", "להינצבו", "לאתריה", "דרב", "אידי", "בר", "אבין", "בעו", "מינייהו", "הוזהרו", "כשרות", "להנשא", "לפסולין", "או", "לא"]

abbrev travellers (first second : Nat) : Nat := first + second
abbrev asked (fitWoman disqualifiedMan : Bool) : Bool := fitWoman && disqualifiedMan

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehoshua-father-of-rav-huna» then decide ((words.drop 4).take 3 = ["בריה", "דרב", "יהושע"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((words.drop 10).take 4 = ["דרב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase (a : Nat) :
    (participant «rav-yehoshua-father-of-rav-huna» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 8 = ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "איקלעו"]) ∧
    (a = 1 → travellers a 1 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold travellers
  omega

theorem consequence (d : Bool) :
    (participant «rav-yehoshua-father-of-rav-huna» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 16).take 4 = ["הוזהרו", "כשרות", "להנשא", "לפסולין"]) ∧
    (asked true d = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoSagesVisitHintzevu
