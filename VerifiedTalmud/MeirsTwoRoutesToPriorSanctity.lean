import VerifiedTalmud.Catalog
/-! 17a:11. Prior means one of the two stated sequences. Track the availability of an explanation for substitution. Use the latter group as the case lacking the first route. -/
namespace Talmud.MeirsTwoRoutesToPriorSanctity
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "מאיר", "ומאחר", "שאין", "קדושין", "מהיכן", "מקדישין", "אלא", "אי", "אתה", "מוצא", "אלא", "במקדיש", "בהמה", "ואח\"כ", "נטרפה", "במקדיש", "ולד", "ויצא", "[דרך]", "דופן", "אבל", "כלאים", "וטומטום", "ואנדרוגינוס", "אי", "אתה", "מוצא", "אלא", "בולדי", "קדשים", "ואליבא", "דרבי", "יהודה", "דאמר", "הולד", "עושה", "תמורה"]

abbrev route (prior offspring permits : Bool) := prior || (offspring && permits)
abbrev voices := («rabbi-meir»,«rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (o p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["תניא", "אמר", "ר'", "מאיר"] ∧
     (words.drop 14).take 4 = ["במקדיש", "בהמה", "ואח\"כ", "נטרפה"] ∧
     (words.drop 18).take 5 = ["במקדיש", "ולד", "ויצא", "[דרך]", "דופן"]) ∧
    (voices.1 = «rabbi-meir» ∧ route true o p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence (a o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 13 = ["אי", "אתה", "מוצא", "אלא", "בולדי", "קדשים", "ואליבא", "דרבי", "יהודה", "דאמר", "הולד", "עושה", "תמורה"]) ∧
    (voices.2 = «rabbi-yehudah-b-ilai» ∧ (route a o true ≠ route a o false ↔ a = false ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.MeirsTwoRoutesToPriorSanctity
