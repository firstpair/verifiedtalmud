import VerifiedTalmud.Catalog
/-! 114b:14. To give the carcass to the resident alien before selling it to a gentile. The first flag is a duty to sustain the recipient; the second that the gentile is owed the same. Rabbi Meir appears in the Hebrew only as an abbreviation and is left out of the people list. It is logical: you are commanded to sustain the one and not the other. Rabbi Yehuda is taken to be the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.ResidentAlienBeforeTheGentile
open Catalog

def words : List String := ["ור\"מ", "אמר", "לך", "האי", "או", "להקדים", "נתינה", "דגר", "למכירה", "דעובד", "כוכבים", "ורבי", "יהודה", "להקדים", "נתינה", "דגר", "למכירה", "דעובד", "כוכבים", "לא", "צריך", "קרא", "סברא", "הוא", "זה", "אתה", "מצווה", "להחיותו", "וזה", "אי", "אתה", "מצווה", "להחיותו:"]

abbrev priority (sustainGer sustainGentile : Bool) : Bool := sustainGer && !sustainGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["להקדים", "נתינה", "דגר", "למכירה", "דעובד", "כוכבים"]) ∧
    (priority true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 8 = ["זה", "אתה", "מצווה", "להחיותו", "וזה", "אי", "אתה", "מצווה"]) ∧
    (priority s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ResidentAlienBeforeTheGentile
