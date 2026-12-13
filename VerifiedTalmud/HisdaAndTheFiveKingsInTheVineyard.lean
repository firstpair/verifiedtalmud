import VerifiedTalmud.Catalog
/-! 103a:11. Scan for all instances of the introductory pronoun. Their immediate successors are exactly the five indexed name positions in order. All five identities are distinct. The field is assigned to Ahaz and the broken wall to Zedekiah. The final name is immediately followed by the explanation concerning the destruction of the Temple. -/
namespace Talmud.HisdaAndTheFiveKingsInTheVineyard
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "רבי", "ירמיה", "בר", "אבא", "מאי", "דכתיב", "(משלי", "כד,", "ל)", "על", "שדה", "איש", "עצל", "עברתי", "ועל", "כרם", "אדם", "חסר", "לב", "והנה", "עלה", "כולו", "קמשונים", "כסו", "פניו", "חרולים", "וגדר", "אבניו", "נהרסה", "על", "שדה", "איש", "עצל", "עברתי", "זה", "אחז", "ועל", "כרם", "אדם", "חסר", "לב", "זה", "מנשה", "והנה", "עלה", "כולו", "קמשונים", "זה", "אמון", "כסו", "פניו", "חרולים", "זה", "יהויקים", "וגדר", "אבניו", "נהרסה", "זה", "צדקיהו", "שנחרב", "בית", "המקדש", "בימיו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def readings : List (Nat × Person) := List.zip [39, 46, 52, 57, 62] [«ahaz», «menasseh-(king-of-judah)», «amon», «jehoiakim», «zedekiah»]
def kings := readings.map Prod.snd
def markers := (List.range words.length).filter fun i => letters (words[i]?.getD "") == letters "זה"

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «ahaz» then decide ((words.drop 39).take 1 = ["אחז"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 46).take 1 = ["מנשה"]) else
  if p = «amon» then decide ((words.drop 52).take 1 = ["אמון"]) else
  if p = «jehoiakim» then decide ((words.drop 57).take 1 = ["יהויקים"]) else
  if p = «zedekiah» then decide ((words.drop 62).take 1 = ["צדקיהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 38).take 2 = ["זה", "אחז"] ∧
     (words.drop 45).take 2 = ["זה", "מנשה"] ∧
     (words.drop 51).take 2 = ["זה", "אמון"] ∧
     (words.drop 56).take 2 = ["זה", "יהויקים"] ∧
     (words.drop 61).take 2 = ["זה", "צדקיהו"]) ∧
    (markers.map (· + 1) = readings.map Prod.fst ∧ kings.length = 5 ∧ kings.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 33).take 7 = ["על", "שדה", "איש", "עצל", "עברתי", "זה", "אחז"] ∧
     (words.drop 58).take 5 = ["וגדר", "אבניו", "נהרסה", "זה", "צדקיהו"] ∧
     (words.drop 63).take 4 = ["שנחרב", "בית", "המקדש", "בימיו"]) ∧
    (kings.head? = some «ahaz» ∧ kings.getLast? = some «zedekiah» ∧ readings.getLast?.map Prod.fst = some (63 - 1)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaAndTheFiveKingsInTheVineyard
