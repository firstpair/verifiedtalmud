import VerifiedTalmud.Catalog
/-! 16b:2. Compare a model that restores the former state after remaking with one that never restores it. Only the old impurity is tracked. For the same remaking status, different restoration results require both a remade vessel and different prior states. -/
namespace Talmud.ShetachRestoredImpurity
open Catalog

def words : List String := ["שמעון", "בן", "שטח", "תיקן", "כתובה", "לאשה", "וגזר", "טומאה", "על", "כלי", "מתכות", "כלי", "מתכות", "דאורייתא", "נינהו", "דכתיב", "(במדבר", "לא,", "כב)", "אך", "את", "הזהב", "ואת", "הכסף", "וגו'", "לא", "נצרכה", "אלא", "לטומאה", "ישנה", "דאמר", "רב", "יהודה", "אמר", "רב", "מעשה", "בשל", "ציון", "המלכה", "שעשתה", "משתה", "לבנה", "ונטמאו", "כל", "כליה", "ושברתן", "ונתנתן", "לצורף", "וריתכן", "ועשה", "מהן", "כלים", "חדשים", "ואמרו", "חכמים", "יחזרו", "לטומאתן", "ישנה"]

abbrev restored (old remade : Bool) := old = true ∧ remade = true

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 2).take 1 = ["שטח"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 31).take 1 = ["רב"]) else
  false

theorem textualCase (old : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["לא", "נצרכה", "אלא", "לטומאה", "ישנה"] ∧
     (words.drop 49).take 4 = ["ועשה", "מהן", "כלים", "חדשים"] ∧
     (words.drop 55).take 3 = ["יחזרו", "לטומאתן", "ישנה"]) ∧
    ((restored old true ↔ False) ↔ old = false) := by
  refine ⟨by decide, ?_⟩
  cases old <;> decide

theorem consequence (a b r : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 4 = ["ונטמאו", "כל", "כליה", "ושברתן"] ∧
     (words.drop 55).take 3 = ["יחזרו", "לטומאתן", "ישנה"]) ∧
    (¬ (restored a r ↔ restored b r) ↔ r = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases r <;> decide

end Talmud.ShetachRestoredImpurity
