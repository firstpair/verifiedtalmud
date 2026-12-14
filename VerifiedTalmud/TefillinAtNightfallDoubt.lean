import VerifiedTalmud.Catalog
/-! 36b:1–2. Rav Ḥisda and Rabba bar Rav Huna. In doubt one neither removes nor dons. Removal at certain nightfall is limited to Shabbat eve. -/
namespace Talmud.TefillinAtNightfallDoubt
open Catalog

def paragraph1 : List String := ["והא", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "מצלו", "בהו", "באורתא", "ההוא", "פליגא"]
def paragraph2 : List String := ["ומי", "אמר", "רבה", "בר", "רב", "הונא", "הכי", "והא", "אמר", "רבה", "בר", "רב", "הונא", "ספק", "חשיכה", "ספק", "לא", "חשיכה", "לא", "חולץ", "ולא", "מניח", "הא", "ודאי", "חשיכה", "חולץ", "התם", "בערב", "שבת", "איתמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev prayedEvening (p : Person) : Bool := if p = «rav-chisda» then true else if p = «rabbah-b-rav-huna» then true else false
abbrev removes (certainNight shabbatEve : Bool) := certainNight && shabbatEve

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 7).take 3 = ["מצלו", "בהו", "באורתא"]) ∧
    (prayedEvening «rav-chisda» = true ∧ prayedEvening «rabbah-b-rav-huna» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 25).take 9 = ["ספק", "חשיכה", "ספק", "לא", "חשיכה", "לא", "חולץ", "ולא", "מניח"] ∧
     (words.drop 38).take 4 = ["התם", "בערב", "שבת", "איתמר"]) ∧
    (removes false e = false ∧ (removes true e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TefillinAtNightfallDoubt
