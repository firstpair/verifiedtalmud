import VerifiedTalmud.Catalog
/-! 117b:2–3. The flags mark that Rabbi Yoḥanan can pray that he not die again and that his decreed time has passed. He goes if prayer can secure it; the Gemara notes that since his time had passed, it had passed. Rav Kahana is not named because the catalog does not settle which Rav Kahana. Rabbi Yoḥanan asked every doubt he had and all were resolved; counts of doubts and answers are taken as equal (three stands for any number). -/
namespace Talmud.RavKahanaRevivedAndAsked
open Catalog

def paragraph2 : List String := ["א\"ל", "אי", "הוה", "ידענא", "דדרכיה", "דמר", "הכי", "לא", "חלשא", "דעתי", "השתא", "ליתי", "מר", "בהדן", "א\"ל", "אי", "מצית", "למיבעי", "רחמי", "דתו", "לא", "שכיבנא", "אזילנא", "ואי", "לא", "לא", "אזילנא", "הואיל", "וחליף", "שעתא", "חליף"]
def paragraph3 : List String := ["תייריה", "אוקמיה", "שייליה", "כל", "ספיקא", "דהוה", "ליה", "ופשטינהו", "ניהליה", "היינו", "דאמר", "ר'", "יוחנן", "דילכון", "אמרי", "דילהון", "היא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev willGo (canPray timePassed : Bool) : Bool := canPray || timePassed
abbrev resolved (doubts answered : Nat) : Bool := decide (answered = doubts)
abbrev asker : Person := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["אי", "מצית", "למיבעי", "רחמי", "דתו", "לא", "שכיבנא", "אזילנא"]) ∧
    (willGo true false = true ∧ willGo false false = false ∧ willGo false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 7 = ["שייליה", "כל", "ספיקא", "דהוה", "ליה", "ופשטינהו", "ניהליה"]) ∧
    (asker = «rabbi-yochanan-b-napacha» ∧ resolved 3 3 = true ∧ resolved 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavKahanaRevivedAndAsked
