import VerifiedTalmud.CatalogAdditions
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
  if p = «shammua-son-of-zaccur» then decide ((words.drop 7).take 1 = ["שמוע"]) else
  if p = «zaccur-father-of-shammua» then decide ((words.drop 9).take 1 = ["זכור"]) else
  if p = «sethur-son-of-michael» then decide ((words.drop 32).take 1 = ["סתור"]) else
  if p = «michael-father-of-sethur» then decide ((words.drop 34).take 1 = ["מיכאל"]) else
  if p = «nahbi-son-of-vophsi» then decide ((words.drop 50).take 1 = ["נחבי"]) else
  if p = «vophsi-father-of-nahbi» then decide ((words.drop 52).take 1 = ["ופסי"]) else
  false

theorem textualCase  :
    (inPassage «shammua-son-of-zaccur» = true ∧
     inPassage «zaccur-father-of-shammua» = true ∧
     inPassage «sethur-son-of-michael» = true ∧
     inPassage «michael-father-of-sethur» = true ∧
     inPassage «nahbi-son-of-vophsi» = true ∧
     inPassage «vophsi-father-of-nahbi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 6 = ["ואנו", "לא", "עלתה", "בידינו", "אלא", "אחד"]) ∧
    (interpreted 1 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shammua-son-of-zaccur» = true ∧
     inPassage «zaccur-father-of-shammua» = true ∧
     inPassage «sethur-son-of-michael» = true ∧
     inPassage «michael-father-of-sethur» = true ∧
     inPassage «nahbi-son-of-vophsi» = true ∧
     inPassage «vophsi-father-of-nahbi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 6 = ["אף", "אנו", "נאמר", "נחבי", "בן", "ופסי"]) ∧
    (interpreted 1 1 = 2 ∧ 12 - interpreted 1 1 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesNamedForTheirDeeds
