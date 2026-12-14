import VerifiedTalmud.Catalog
/-! 145b:10. Count the birds, the Festivals, the scholars and the gentiles once each. The flags record that the birds of Babylonia are fat and that fatter birds are found in the wilderness of Gaza. Rabbi Yoḥanan was dozing and afterwards gave other answers. -/
namespace Talmud.BirdsOfBabylonia
open Catalog

def words : List String := ["יתיב", "רבי", "חייא", "בר", "אבא", "ורבי", "אסי", "קמיה", "דרבי", "יוחנן", "ויתיב", "רבי", "יוחנן", "וקא", "מנמנם", "אמר", "ליה", "רבי", "חייא", "בר", "אבא", "לרבי", "אסי", "מפני", "מה", "עופות", "שבבבל", "שמנים", "א\"ל", "כלך", "למדבר", "עזה", "ואראך", "שמנים", "מהן", "מפני", "מה", "מועדים", "שבבבל", "שמחים", "מפני", "שהן", "עניים", "מפני", "מה", "ת\"ח", "שבבבל", "מצויינין", "לפי", "שאינן", "בני", "תורה", "מפני", "מה", "עובדי", "כוכבים", "מזוהמי'", "מפני", "שאוכלין", "שקצי'", "ורמשי'"]

abbrev fattest (babylonFat gazaFatter : Bool) := babylonFat && !gazaFatter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["ורבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["מפני", "מה", "עופות", "שבבבל", "שמנים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["כלך", "למדבר", "עזה", "ואראך", "שמנים", "מהן"]) ∧
    (fattest b g = true ↔ b = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.BirdsOfBabylonia
