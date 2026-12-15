import VerifiedTalmud.Catalog
/-! 34b:5–6. The inputs are names interpreted by tradition and names added. The spies were named for their deeds, but only one, Sethur son of Michael, was interpreted. He adds Nahbi son of Vophsi, making two of the twelve, leaving ten. -/
namespace Talmud.SpiesNamedForTheirDeeds
open Catalog

def paragraph5 : List String := ["(במדבר", "יג,", "ד)", "ואלה", "שמותם", "למטה", "ראובן", "שמוע", "בן", "זכור", "אמר", "רבי", "יצחק", "דבר", "זה", "מסורת", "בידינו", "מאבותינו", "מרגלים", "על", "שם", "מעשיהם", "נקראו", "ואנו", "לא", "עלתה", "בידינו", "אלא", "אחד", "(במדבר", "יג,", "יג)", "סתור", "בן", "מיכאל", "סתור", "שסתר", "מעשיו", "של", "הקב\"ה", "מיכאל", "שעשה", "עצמו", "מך"]
def paragraph6 : List String := ["אמר", "רבי", "יוחנן", "אף", "אנו", "נאמר", "נחבי", "בן", "ופסי", "נחבי", "שהחביא", "דבריו", "של", "הקב\"ה", "ופסי", "שפיסע", "על", "מדותיו", "של", "הקב\"ה"]

def words : List String := paragraph5 ++ paragraph6
abbrev interpreted (ours added : Nat) : Nat := ours + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 6 = ["ואנו", "לא", "עלתה", "בידינו", "אלא", "אחד"]) ∧
    (interpreted 1 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 6 = ["אף", "אנו", "נאמר", "נחבי", "בן", "ופסי"]) ∧
    (interpreted 1 1 = 2 ∧ 12 - interpreted 1 1 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesNamedForTheirDeeds
