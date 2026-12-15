import VerifiedTalmud.Catalog
/-! 50a:20–21. After the first and second hours he said she was at peace; after the third, that she had come up. The first flag marks a matter that distressed the righteous Neḥunya, who dug wells for pilgrims, the second that his offspring would stumble by that same matter. He reasoned that it could not be. -/
namespace Talmud.RamLedByAnOldMan
open Catalog

def paragraph20 : List String := ["תנו", "רבנן", "מעשה", "בבתו", "של", "נחוניא", "חופר", "שיחין", "שנפלה", "לבור", "גדול", "באו", "והודיעו", "את", "רבי", "חנינא", "בן", "דוסא", "שעה", "ראשונה", "אמר", "להם", "שלום", "שניה", "אמר", "להם", "שלום", "שלישית", "אמר", "להם", "עלתה"]
def paragraph21 : List String := ["אמרו", "לה", "מי", "העלך", "אמרה", "להם", "זכר", "של", "רחלים", "נזדמן", "לי", "וזקן", "אחד", "מנהיגו", "אמרו", "לו", "נביא", "אתה", "אמר", "להם", "לא", "נביא", "אנכי", "ולא", "בן", "נביא", "אנכי", "אלא", "כך", "אמרתי", "דבר", "שאותו", "צדיק", "מצטער", "בו", "יכשל", "בו", "זרעו"]

def words : List String := paragraph20 ++ paragraph21
abbrev ascended (hoursPassed : Nat) : Bool := 3 ≤ hoursPassed
abbrev offspringStumbles (righteousDistressed sameMatter : Bool) : Bool := !(righteousDistressed && sameMatter)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 14).take 4 = ["רבי", "חנינא", "בן", "דוסא"]) else
  if p = «rabbi-nehunya-the-well-digger» then decide ((words.drop 5).take 3 = ["נחוניא", "חופר", "שיחין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rabbi-nehunya-the-well-digger» = true ∧
     (words.drop 18).take 13 = ["שעה", "ראשונה", "אמר", "להם", "שלום", "שניה", "אמר", "להם", "שלום", "שלישית", "אמר", "להם", "עלתה"]) ∧
    (ascended 1 = false ∧ ascended 2 = false ∧ ascended 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rabbi-nehunya-the-well-digger» = true ∧
     (words.drop 61).take 8 = ["דבר", "שאותו", "צדיק", "מצטער", "בו", "יכשל", "בו", "זרעו"]) ∧
    (offspringStumbles true true = false ∧ offspringStumbles false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RamLedByAnOldMan
