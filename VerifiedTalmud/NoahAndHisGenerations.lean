import VerifiedTalmud.Catalog
/-! 108a:17. Rabbi Yoḥanan and Reish Lakish share the judgment concerning Noah in his own generations. It is only the comparison with other generations that separates them. Within the two readings, extending the predicate for Noah to every setting is equivalent to selecting Reish Lakish’s reading. -/
namespace Talmud.NoahAndHisGenerations
open Catalog

def words : List String := ["(בראשית", "ו,", "ט)", "אלה", "תולדות", "נח", "[נח", "איש", "צדיק", "תמים", "היה", "בדורותיו]", "א\"ר", "יוחנן", "בדורותיו", "ולא", "בדורות", "אחרים", "וריש", "לקיש", "אמר", "בדורותיו", "כ\"ש", "בדורות", "אחרים"]

def righteous (reader subject : Person) (hisOwn : Bool) := decide (subject = «noah») && (hisOwn || decide (reader = «rabbi-shimon-b-lakish»))

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 4).take 2 = ["תולדות", "נח"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["יוחנן", "בדורותיו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «noah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 4 = ["בדורותיו", "ולא", "בדורות", "אחרים"] ∧
     (words.drop 21).take 4 = ["בדורותיו", "כ\"ש", "בדורות", "אחרים"]) ∧
    (righteous «rabbi-yochanan-b-napacha» «noah» g = righteous «rabbi-shimon-b-lakish» «noah» g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Person) :
    (inPassage «noah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 3 = ["אלה", "תולדות", "נח"] ∧
     (words.drop 18).take 7 = ["וריש", "לקיש", "אמר", "בדורותיו", "כ\"ש", "בדורות", "אחרים"]) ∧
    ((p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish») → ((∀ g, righteous p «noah» g = true) ↔ p = «rabbi-shimon-b-lakish»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.NoahAndHisGenerations
