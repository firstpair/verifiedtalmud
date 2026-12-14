import VerifiedTalmud.Catalog
/-! 22b:12–13. The flags mark a carcass and dirt being alike in inedibility, and the carcass rule needing an olive-bulk. If a carcass were like dirt, the olive-bulk rule would carry over to Rava’s oath on dirt. Dirt is not food at all, while a carcass is food on which “a lion crouches”, a prohibition; they are not alike, so nothing follows for dirt. -/
namespace Talmud.OathNotToEatDirt
open Catalog

def paragraph12 : List String := ["אלא", "תפשוט", "דבעי", "רבא", "שבועה", "שלא", "אוכל", "עפר", "בכמה", "תפשוט", "דעד", "דאיכא", "כזית", "דהא", "נבילה", "כעפר", "דמיא", "וטעמא", "דפריש", "הא", "לא", "פריש", "דעתיה", "אכזית"]
def paragraph13 : List String := ["לא", "עפר", "לאו", "בר", "אכילה", "הוא", "כלל", "נבילה", "בת", "אכילה", "ואריא", "הוא", "דרביע", "עילווה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev resolves (bothInedible carcassNeedsOlive : Bool) : Bool := bothInedible && carcassNeedsOlive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דבעי", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["דהא", "נבילה", "כעפר", "דמיא"]) ∧
    (resolves true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 3 = ["ואריא", "הוא", "דרביע"]) ∧
    (resolves false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OathNotToEatDirt
