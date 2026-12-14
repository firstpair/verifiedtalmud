import VerifiedTalmud.Catalog
/-! 11b:8–9. The first flag marks that an act was done to her, the second that a person did it. A non-virgin has both; the one struck by wood has only the first. Rabbi Meir is written ר"מ and not linked. Rav Naḥman cites the mishna in which Rabban Gamliel (written ר"ג, not linked) and Rabbi Eliezer believe her. The first flag marks their view, the second her claim. -/
namespace Talmud.BelievedThatWoodStruckHer
open Catalog

def paragraph8 : List String := ["ור\"מ", "אמאי", "מדמי", "לה", "לבוגרת", "נדמייה", "לבעולה", "בעולה", "איתעביד", "בה", "מעשה", "בידי", "אדם", "הא", "לא", "איתעביד", "בה", "מעשה", "בידי", "אדם", "ורבנן", "אדמדמו", "לה", "לבעולה", "נדמייה", "לבוגרת", "בוגרת", "לא", "איתעביד", "בה", "מעשה", "כלל", "הא", "איתעביד", "בה", "מעשה"]
def paragraph9 : List String := ["אבל", "לא", "הכיר", "בה", "לדברי", "הכל", "ולא", "כלום", "מתיב", "רב", "נחמן", "היא", "אומרת", "מוכת", "עץ", "אני", "והוא", "אומר", "לא", "כי", "אלא", "דרוסת", "איש", "את", "ר\"ג", "ור'", "אליעזר", "אומרים", "נאמנת"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeNonVirgin (actDone byPerson : Bool) := actDone && byPerson
abbrev believed (lenientView claimsWood : Bool) := lenientView && claimsWood

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 44).take 3 = ["מתיב", "רב", "נחמן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 61).take 3 = ["ור'", "אליעזר", "אומרים"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 13 = ["בעולה", "איתעביד", "בה", "מעשה", "בידי", "אדם", "הא", "לא", "איתעביד", "בה", "מעשה", "בידי", "אדם"]) ∧
    (likeNonVirgin true false = false ∧ likeNonVirgin true true = true ∧ likeNonVirgin false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 47).take 12 = ["היא", "אומרת", "מוכת", "עץ", "אני", "והוא", "אומר", "לא", "כי", "אלא", "דרוסת", "איש"]) ∧
    (believed true true = true ∧ believed false c = false ∧ believed v false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

end Talmud.BelievedThatWoodStruckHer
