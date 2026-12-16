import VerifiedTalmud.Catalog
/-! 23a:1. Rabbi Yehoshua ben Levi introduces the lantern at the end of 22b. It burned through Shabbat. Relighting after Shabbat supplies a new lighting but no new placement. Doing both acts would fit either theory. Only the shorter instruction distinguishes them, agreeing with the blessing that names lighting. -/
namespace Talmud.RelightingTheStationaryLantern
open Catalog

def words : List String := ["עששית", "שהיתה", "דולקת", "והולכת", "כל", "היום", "כלו", "למוצ\"ש", "מכבה", "ומדליקה", "אי", "אמרת", "בשלמא", "הדלקה", "עושה", "מצוה", "שפיר", "אלא", "אי", "אמרת", "הנחה", "עושה", "מצוה", "האי", "מכבה", "ומדליקה", "מכבה", "ומגביהה", "ומניחה", "ומדליקה", "מיבעי", "ליה", "ועוד", "מדקא", "מברכינן", "אשר", "קדשנו", "במצותיו", "וצונו", "להדליק", "נר", "של", "חנוכה", "ש\"מ", "הדלקה", "עושה", "מצוה", "ש\"מ"]

abbrev fulfills836 (lighting relit replaced : Bool) := if lighting then relit else replaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["עששית"]) else
  false

theorem textualCase (lighting : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 2 = ["מכבה", "ומדליקה"]) ∧
    (fulfills836 lighting true false = true ↔ lighting = true) := by
  refine ⟨by decide, ?_⟩
  cases lighting <;> decide

theorem consequence (lighting : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 4 = ["מכבה", "ומגביהה", "ומניחה", "ומדליקה"] ∧
     (words.drop 39).take 4 = ["להדליק", "נר", "של", "חנוכה"]) ∧
    (fulfills836 lighting true true = true ∧ (fulfills836 lighting true true ≠ fulfills836 lighting true false ↔ lighting = false)) := by
  refine ⟨by decide, ?_⟩
  cases lighting <;> decide

end Talmud.RelightingTheStationaryLantern
