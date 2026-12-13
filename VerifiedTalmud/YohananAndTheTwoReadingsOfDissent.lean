import VerifiedTalmud.Catalog
/-! 76b:19. The genealogy identifies the grandson of Rabbi. Strip pointing and compare the two disputed nouns. Their final three letters coincide, while their beginnings differ in both text and length. Replacing a single letter without insertion or deletion preserves length. The alternatives differ in length even after stripping diacritics. -/
namespace Talmud.YohananAndTheTwoReadingsOfDissent
open Catalog

def words : List String := ["א\"ר", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ר'", "יהודה", "נשיאה", "בנו", "של", "ר\"ג", "בר", "רבי", "הורה", "ולא", "הודו", "לו", "כל", "סיעתו", "ואמרי", "לה", "כל", "שעתו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def forms := [(words.drop 21).take 2, (words.drop 25).take 2]
def readings := forms.map fun f => letters (f[1]?.getD "")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-nesia-(i)» then decide ((words.drop 10).take 2 = ["יהודה", "נשיאה"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((words.drop 14).take 3 = ["ר\"ג", "בר", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 10).take 7 = ["יהודה", "נשיאה", "בנו", "של", "ר\"ג", "בר", "רבי"] ∧
     (words.drop 18).take 5 = ["ולא", "הודו", "לו", "כל", "סיעתו"] ∧
     (words.drop 23).take 4 = ["ואמרי", "לה", "כל", "שעתו"]) ∧
    (readings = ["סיעתו".toList, "שעתו".toList] ∧ readings.map (fun l => l.drop (l.length-3)) = ["עתו".toList,"עתו".toList]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 21).take 2 = ["כל", "סיעתו"] ∧
     (words.drop 25).take 2 = ["כל", "שעתו"]) ∧
    (¬ ∃ f : Char → Char, ("סיעתו".toList.map f) = "שעתו".toList) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have l := congrArg List.length h; rw [List.length_map] at l; contradiction

end Talmud.YohananAndTheTwoReadingsOfDissent
