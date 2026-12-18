import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 34a:16–17. The verse speaks of testimony established by sight without knowledge or knowledge without sight, which is possible only in monetary cases; capital cases need both. Rabbi Aḥa convicts on knowledge without sight, as with the camel found dead beside the rutting camel. Rabbi Aḥa, a tanna, has no catalog entry of his own and is left unnamed. -/
namespace Talmud.SightWithoutKnowledgeInMonetaryTestimony
open Catalog

def paragraph16 : List String := ["ר'", "יוסי", "הגלילי", "אומר", "והוא", "עד", "או", "ראה", "או", "ידע", "בעדות", "המתקיימת", "בראיה", "בלא", "ידיעה", "ובידיעה", "בלא", "ראיה", "הכתוב", "מדבר"]
def paragraph17 : List String := ["א\"ל", "רב", "פפא", "לאביי", "לימא", "ר'", "יוסי", "הגלילי", "לית", "ליה", "דר'", "אחא", "דתניא", "ר'", "אחא", "אומר", "גמל", "האוחר", "בין", "הגמלים", "ונמצא", "גמל", "הרוג", "בצידו", "בידוע", "שזה", "הרגו", "דאי", "אית", "ליה", "דר'", "אחא", "בדיני", "נפשות", "נמי", "משכחת", "לה", "כר\"ש", "בן", "שטח"]

def words : List String := paragraph16 ++ paragraph17
abbrev establishesMoney (seeing knowing : Bool) := seeing || knowing
abbrev convictsCapital (seeing knowing : Bool) := seeing && knowing
abbrev convictsByAha (seeing knowing : Bool) := knowing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["לאביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((paragraph17.drop 37).take 3 = ["כר\"ש", "בן", "שטח"]) else
  false

theorem textualCase  :
    (participant «shimon-b-shetach» = true) ∧
    ((inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 8 = ["בעדות", "המתקיימת", "בראיה", "בלא", "ידיעה", "ובידיעה", "בלא", "ראיה"]) ∧
    (establishesMoney true false = true ∧ convictsCapital true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «shimon-b-shetach» = true) ∧
    ((inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 3 = ["בידוע", "שזה", "הרגו"]) ∧
    (convictsByAha false true = true ∧ convictsCapital false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SightWithoutKnowledgeInMonetaryTestimony
