import VerifiedTalmud.Catalog
/-! 69b:1. Compare the adjacent designations of the same recipient. Our friend is the wording under criticism. Identify the immediate answer as mourner. Keep the supporting reference to a house of mourning separate. -/
namespace Talmud.HunaOurFriendAndTheMourner
open Catalog

def words : List String := ["גופא", "דעובדא", "היכי", "הוה", "א\"ל", "הכי", "והכי", "הוה", "מעשה", "אמר", "ליה", "גברא", "דלא", "ידע", "מאי", "ניהו", "מרזיחא", "שלח", "ליה", "לרב", "הונא", "הונא", "חברין", "מאי", "מרזיחא", "אבל", "דכתיב", "(ירמיהו", "טז,", "ה)", "כה", "אמר", "ה'", "אל", "תבא", "בית", "מרזח", "וגו':"]

abbrev titleWords := (words.drop 19).take 2
abbrev address := (words.drop 21).take 2
abbrev gloss := (words.drop 23).take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 19).take 4 = ["לרב", "הונא", "הונא", "חברין"]) ∧
    (address = ["הונא","חברין"] ∧ titleWords = ["לרב","הונא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 23).take 3 = ["מאי", "מרזיחא", "אבל"] ∧
     (words.drop 33).take 4 = ["אל", "תבא", "בית", "מרזח"]) ∧
    (gloss = ["מאי","מרזיחא","אבל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaOurFriendAndTheMourner
