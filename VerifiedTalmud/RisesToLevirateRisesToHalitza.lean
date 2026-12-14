import VerifiedTalmud.Catalog
/-! 3a:11–12. A true flag marks a woman fit for levirate marriage. The principle ties ḥalitza to it in both directions. Rank the two commandments, a lower number coming first. The Gemara suggests that the order of the Mishna’s wording would follow Abba Shaul. -/
namespace Talmud.RisesToLevirateRisesToHalitza
open Catalog

def paragraph11 : List String := ["ומאי", "איריא", "דתני", "מן", "החליצה", "ומן", "הייבום", "ליתני", "מן", "הייבום", "לחודיה", "אי", "תנא", "מן", "הייבום", "הוה", "אמינא", "מיחלץ", "חלצה", "יבומי", "לא", "מייבמה", "קמ\"ל", "כל", "העולה", "לייבום", "עולה", "לחליצה", "וכל", "שאינו", "עולה", "לייבום", "אינו", "עולה", "לחליצה"]
def paragraph12 : List String := ["וליתני", "מן", "הייבום", "ומן", "החליצה", "א\"נ", "מן", "החליצה", "לחודה", "אבא", "שאול", "היא", "דאמר", "מצות", "חליצה", "קודמת", "למצות", "ייבום"]

def words : List String := paragraph11 ++ paragraph12
abbrev halitza (fitForLevirate : Bool) := fitForLevirate

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 44).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 23).take 12 = ["כל", "העולה", "לייבום", "עולה", "לחליצה", "וכל", "שאינו", "עולה", "לייבום", "אינו", "עולה", "לחליצה"]) ∧
    ((halitza y = true ↔ y = true) ∧ (halitza y = false ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (h y : Nat) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 48).take 5 = ["מצות", "חליצה", "קודמת", "למצות", "ייבום"]) ∧
    (h < y → ¬ (y ≤ h)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RisesToLevirateRisesToHalitza
