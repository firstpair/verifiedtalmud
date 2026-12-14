import VerifiedTalmud.Catalog
/-! 32b:14–16. A true flag marks an altar offering, a false one an animal consecrated for Temple upkeep. Rabbi Yoḥanan includes both. Reish Lakish explains that Rabbi Shimon concedes for altar offerings and disagrees only for Temple upkeep. -/
namespace Talmud.TempleUpkeepAnimalsThatDied
open Catalog

def paragraph14 : List String := ["תנן", "ר\"ש", "אומר", "קדשי", "בדק", "הבית", "שמתו", "יפדו", "בשלמא", "לרבי", "יוחנן", "דאמר", "לרבנן", "אחד", "זה", "ואחד", "זה", "היו", "בכלל", "העמדה", "והערכה", "היינו", "דאיצטריך", "ר\"ש", "לפרושי", "קדשי", "בדק", "הבית", "שמתו", "יפדו"]
def paragraph15 : List String := ["אלא", "לר\"ל", "למה", "ליה", "לפרושי", "לימא", "אם", "מתו", "יפדו"]
def paragraph16 : List String := ["אמר", "לך", "ריש", "לקיש", "ר\"ש", "לא", "הוה", "ידע", "מאי", "דאמר", "ת\"ק", "וה\"ק", "ליה", "אי", "בקדשי", "מזבח", "מודינא", "לך", "בקדשי", "בדק", "הבית", "אם", "מתו", "יפדו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev rabbisRequireStanding (_altar : Bool) := true
abbrev shimonRedeems (altar : Bool) := !altar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 41).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 8 = ["אחד", "זה", "ואחד", "זה", "היו", "בכלל", "העמדה", "והערכה"]) ∧
    (rabbisRequireStanding a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 57).take 6 = ["בקדשי", "בדק", "הבית", "אם", "מתו", "יפדו"]) ∧
    (shimonRedeems a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TempleUpkeepAnimalsThatDied
