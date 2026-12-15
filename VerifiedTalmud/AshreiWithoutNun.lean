import VerifiedTalmud.Catalog
/-! 4b:20–21. The flags mark that the psalm is alphabetical and that it contains “You open Your hand”. Each alone appears elsewhere; Ashrei has both. o counts omitted letters. Rabbi Yoḥanan: the nun verse is left out because it would speak of Israel’s fall; with one letter of twenty-two omitted there are twenty-one alphabetical verses. -/
namespace Talmud.AshreiWithoutNun
open Catalog

def paragraph20 : List String := ["אלא", "משום", "דאית", "ביה", "תרתי"]
def paragraph21 : List String := ["אמר", "רבי", "יוחנן", "מפני", "מה", "לא", "נאמר", "נו\"ן", "באשרי", "מפני", "שיש", "בה", "מפלתן", "של", "שונאי", "ישראל", "דכתיב", "(עמוס", "ה,", "ב)", "נפלה", "לא", "תוסיף", "קום", "בתולת", "ישראל"]

def words : List String := paragraph20 ++ paragraph21
abbrev praised (alphabetical opensHand : Bool) : Bool := alphabetical && opensHand
abbrev verses (letters omitted : Nat) : Nat := letters - omitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אלא", "משום", "דאית", "ביה", "תרתי"]) ∧
    (praised a o = true ↔ a = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence (o : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["מפני", "מה", "לא", "נאמר", "נו\"ן", "באשרי"]) ∧
    (o = 1 → verses 22 o = 21) := by
  refine ⟨by decide, ?_⟩
  unfold verses
  omega

end Talmud.AshreiWithoutNun
